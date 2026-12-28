#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <initializer_list>
#include <iostream>
#include <limits>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using Mask = std::uint32_t;
using Wide = std::uint64_t;
using Integer = long long;
using Clock = std::chrono::steady_clock;
using Time = Clock::time_point;

Time started;
Time globalDeadline;

struct Expired {};

Time deadlineAfter(int seconds) {
    return std::min(
        globalDeadline,
        Clock::now() + std::chrono::seconds(seconds)
    );
}

double elapsedSeconds() {
    return std::chrono::duration<double>(
        Clock::now() - started
    ).count();
}

struct Budget {
    Time deadline;
    Wide operations = 0;

    explicit Budget(int seconds)
        : deadline(deadlineAfter(seconds)) {}

    void check() const {
        if (Clock::now() >= deadline) {
            throw Expired{};
        }
    }

    void tick() {
        ++operations;
        if ((operations & 32767ULL) == 0) {
            check();
        }
    }
};

// ================================================================
// PART A. Direct planar geometry.
//
// Construct a 32-point set with integer coordinates. The construction
// is independent of the paper's programs and SAT encodings.
//
// The subsequent verification does not assume that the construction
// avoids convex heptagons. That fact is checked explicitly.
//
// For six points in convex position, in counterclockwise order,
// another point in general position makes all seven convex precisely
// when it lies outside exactly one of the six directed hull edges.
//
// Indeed, an inserted hull vertex replaces precisely one old edge.
// Conversely, if just one edge is lost, all six old vertices retain
// supporting edges, and the new point is exterior.
//
// The signs relative to all old pair lines are constant in each open
// cell of their arrangement. Every open cell is incident to a
// nonempty interval of some line. Sweeping every pair line, and
// examining both sides of each interval, therefore tests every
// possible general-position extension.
//
// All event comparisons below use exact integer arithmetic.
// ================================================================

namespace geometry {

struct Point {
    Integer x;
    Integer y;
};

Integer orientation(const Point& a,
                    const Point& b,
                    const Point& c) {
    return (b.x - a.x) * (c.y - a.y)
         - (b.y - a.y) * (c.x - a.x);
}

std::vector<Point> constructFrame() {
    std::vector<Point> result;

    for (int weight = 0; weight <= 5; ++weight) {
        int index = 0;
        unsigned previous = 0;
        Integer descent = 0;

        for (unsigned word = 0; word < 32; ++word) {
            if (std::popcount(word) != weight) {
                continue;
            }

            if (index != 0) {
                int width = static_cast<int>(
                    std::bit_width(previous ^ word)
                );

                Integer step = 1;
                for (int level = 2; level < width; ++level) {
                    step *= 10;
                }
                descent += step;
            }

            result.push_back({
                256LL * weight + index,
                20000LL * weight * (11 - weight) - descent
            });

            previous = word;
            ++index;
        }
    }

    return result;
}

struct Line {
    int first;
    int second;
};

struct Event {
    Integer numerator;
    Integer denominator;
    int line;
};

bool earlierEvent(const Event& a, const Event& b) {
    return a.numerator * b.denominator
         < b.numerator * a.denominator;
}

struct Hexagon {
    std::array<int, 6> edges{};
};

struct Report {
    int size = 0;
    bool generalPosition = false;
    bool hexagonsComplete = false;
    bool oldSeven = false;
    bool complete = false;
    bool gap = false;
    bool timedOut = false;
    Wide subsets = 0;
    Wide hexagons = 0;
    Wide testedSides = 0;
    int linesFinished = 0;
    int gapLine = -1;
};

// The frame has x-range at most 1289 and y-range at most 609000.
// A determinant of two difference vectors has absolute value at
// most 2*1289*609000. Products of two such determinants are strictly
// below the signed 64-bit limit.
//
// This check is performed before the arrangement calculation so
// that a changed input cannot silently invalidate the arithmetic.

bool coordinateBounds(const std::vector<Point>& points) {
    if (points.empty()) {
        return false;
    }

    Integer xmin = points.front().x;
    Integer xmax = xmin;
    Integer ymin = points.front().y;
    Integer ymax = ymin;

    for (const auto& point : points) {
        xmin = std::min(xmin, point.x);
        xmax = std::max(xmax, point.x);
        ymin = std::min(ymin, point.y);
        ymax = std::max(ymax, point.y);
    }

    return xmax - xmin <= 1289 &&
           ymax - ymin <= 609000;
}

Report sweep(const std::vector<Point>& points, int seconds) {
    Report report;
    report.size = static_cast<int>(points.size());

    int n = report.size;
    if (n < 6 || n > 32 || !coordinateBounds(points)) {
        return report;
    }

    Budget budget(seconds);

    try {
        budget.check();

        int code[32][32]{};
        std::vector<Line> lines;

        for (int i = 0; i < n; ++i) {
            if (i && points[i - 1].x >= points[i].x) {
                return report;
            }

            for (int j = i + 1; j < n; ++j) {
                int id = static_cast<int>(lines.size());

                code[i][j] = 2 * id;
                code[j][i] = 2 * id + 1;

                lines.push_back({i, j});

                for (int k = j + 1; k < n; ++k) {
                    if (orientation(points[i], points[j],
                                    points[k]) == 0) {
                        return report;
                    }
                }
            }
        }

        report.generalPosition = true;

        std::vector<Hexagon> hexagons;
        std::vector<std::vector<int>> incident(lines.size());

        std::array<int, 6> chosen{0, 1, 2, 3, 4, 5};

        for (;;) {
            budget.tick();
            ++report.subsets;

            // Andrew's monotone-chain construction on a subset
            // already sorted by increasing x.
            int hull[12]{};
            int length = 0;

            auto appendHull = [&](int vertex, int threshold) {
                while (length >= threshold &&
                       orientation(
                           points[hull[length - 2]],
                           points[hull[length - 1]],
                           points[vertex]
                       ) <= 0) {
                    --length;
                }
                hull[length++] = vertex;
            };

            for (int vertex : chosen) {
                appendHull(vertex, 2);
            }

            int threshold = length + 1;

            for (int index = 4; index >= 0; --index) {
                appendHull(chosen[index], threshold);
            }

            --length;

            if (length == 6) {
                Hexagon hexagon;
                Mask vertices = 0;
                int id = static_cast<int>(hexagons.size());

                for (int edge = 0; edge < 6; ++edge) {
                    int a = hull[edge];
                    int b = hull[(edge + 1) % 6];
                    int tag = code[a][b];

                    hexagon.edges[edge] = tag;
                    vertices |= Mask(1) << a;

                    incident[tag / 2].push_back(
                        2 * id + (tag & 1)
                    );
                }

                hexagons.push_back(hexagon);

                // This independently checks for a heptagon already
                // present among the old points.
                for (int other = 0;
                     other < n && !report.oldSeven;
                     ++other) {
                    if (vertices & (Mask(1) << other)) {
                        continue;
                    }

                    int exterior = 0;

                    for (int edge = 0; edge < 6; ++edge) {
                        int a = hull[edge];
                        int b = hull[(edge + 1) % 6];

                        exterior += orientation(
                            points[a], points[b], points[other]
                        ) < 0;
                    }

                    if (exterior == 1) {
                        report.oldSeven = true;
                    }
                }
            }

            int index = 5;

            while (index >= 0 &&
                   chosen[index] == n - 6 + index) {
                --index;
            }

            if (index < 0) {
                break;
            }

            ++chosen[index];

            for (int j = index + 1; j < 6; ++j) {
                chosen[j] = chosen[j - 1] + 1;
            }
        }

        report.hexagons = hexagons.size();
        report.hexagonsComplete = true;

        int lineCount = static_cast<int>(lines.size());

        std::vector<int> negative(lineCount);
        std::vector<int> exteriorCount(hexagons.size());

        std::vector<Event> events;
        events.reserve(lines.size());

        for (int pivot = 0; pivot < lineCount; ++pivot) {
            budget.check();
            events.clear();

            const Point& origin =
                points[lines[pivot].first];

            const Point& destination =
                points[lines[pivot].second];

            // Parameterize the pivot line by
            // q(t) = origin + t*(destination-origin).
            //
            // Every other oriented pair line has sign c+d*t.
            // At an event t=-c/d, its sign changes.
            for (int id = 0; id < lineCount; ++id) {
                if (id == pivot) {
                    negative[id] = 0;
                    continue;
                }

                const Point& a = points[lines[id].first];
                const Point& b = points[lines[id].second];

                Integer constant = orientation(a, b, origin);
                Integer slope =
                    orientation(a, b, destination) - constant;

                if (slope == 0) {
                    if (constant == 0) {
                        // Coincident old lines would violate
                        // the general-position requirement.
                        return report;
                    }

                    negative[id] = constant < 0;
                    continue;
                }

                negative[id] = slope > 0;

                if (slope < 0) {
                    slope = -slope;
                    constant = -constant;
                }

                events.push_back({-constant, slope, id});
            }

            std::sort(events.begin(), events.end(), earlierEvent);

            int witnesses = 0;

            for (std::size_t id = 0;
                 id < hexagons.size(); ++id) {
                budget.tick();

                int count = 0;

                for (int tag : hexagons[id].edges) {
                    count += negative[tag / 2] ^ (tag & 1);
                }

                exteriorCount[id] = count;
                witnesses += count == 1;
            }

            // Maintain the number of currently witnessing hexagons.
            // Only hexagons incident to a changed line need updates.
            auto flip = [&](int line) {
                int before = negative[line];

                for (int tag : incident[line]) {
                    budget.tick();

                    int id = tag / 2;
                    int reversed = tag & 1;
                    int& count = exteriorCount[id];

                    witnesses -= count == 1;

                    if (before ^ reversed) {
                        --count;
                    } else {
                        ++count;
                    }

                    witnesses += count == 1;
                }

                negative[line] ^= 1;
            };

            std::size_t cursor = 0;

            for (;;) {
                ++report.testedSides;

                if (witnesses == 0) {
                    report.gap = true;
                    report.gapLine = pivot;
                    return report;
                }

                // Moving infinitesimally through the pivot line
                // reverses that sign alone.
                flip(pivot);

                ++report.testedSides;

                if (witnesses == 0) {
                    report.gap = true;
                    report.gapLine = pivot;
                    return report;
                }

                if (cursor == events.size()) {
                    break;
                }

                std::size_t first = cursor;

                // Simultaneous intersections must be grouped.
                // Intermediate sign patterns at the same parameter
                // need not correspond to an open arrangement cell.
                do {
                    flip(events[cursor].line);
                    ++cursor;
                } while (
                    cursor < events.size() &&
                    !earlierEvent(events[first], events[cursor])
                );
            }

            ++report.linesFinished;
        }

        report.complete = true;
    } catch (const Expired&) {
        report.timedOut = true;
    }

    return report;
}

} // namespace geometry

// ================================================================
// PART B. Diagrams, signs and exact signed-order recognition.
// ================================================================

constexpr int MAXIMUM = 32;
constexpr int WIDTH = 18;
constexpr Mask FULL = (Mask(1) << WIDTH) - 1;
constexpr int MASK_COUNT = 1 << WIDTH;

const std::array<int, WIDTH> CUT = {
    333, 332, 331, 322, 330, 321, 222, 320, 311,
    221, 310, 220, 211, 300, 210, 111, 200, 110
};

using Profile = std::array<int, 4>;

const std::vector<Profile> TYPES = {
    {16, 16, 0, 0},
    {18, 15, 3, 0},
    {15, 15, 6, 0},
    {16, 15, 5, 5},
    {17, 15, 5, 4}
};

struct Rule {
    std::vector<int> absent;
    std::vector<int> present;
};

const std::vector<Rule> HARD_RULES = {
    {{300, 210, 111}, {310, 211}},
    {{210, 111, 200}, {211}},
    {{310, 211, 300, 210, 111, 110}, {311}},
    {{320, 310, 211, 300, 111, 110}, {311}}
};

// A shape is a 16-bit Ferrers diagram with four rows.
// Its row coordinate is the negative rank D.
// Its column coordinate is the positive rank I.

int lowBits(int length) {
    return (1 << length) - 1;
}

int shape(int a, int b, int c, int d) {
    return lowBits(a) |
           (lowBits(b) << 4) |
           (lowBits(c) << 8) |
           (lowBits(d) << 12);
}

int smallShapeNumber(int number) {
    return shape(
        number / 100,
        (number / 10) % 10,
        number % 10,
        0
    );
}

bool contained(int smaller, int larger) {
    return (smaller & ~larger) == 0;
}

int transposeShape(int value) {
    int result = 0;

    for (int row = 0; row < 4; ++row) {
        for (int column = 0; column < 4; ++column) {
            if (value & (1 << (4 * row + column))) {
                result |= 1 << (4 * column + row);
            }
        }
    }

    return result;
}

bool endsCup(int value) {
    return (value & (1 << 3)) != 0;
}

bool endsCap(int value) {
    return (value & (1 << 12)) != 0;
}

bool isSmall(int value) {
    return !endsCup(value) && !endsCap(value);
}

bool displayShape(int value) {
    return !(endsCup(value) && endsCap(value));
}

std::vector<int> allShapes;
std::vector<int> smallShapes;
std::vector<int> displayShapes;

std::array<Wide, 65536> nameBit{};
std::array<Wide, 65536> downward{};
std::array<Wide, 65536> upward{};
std::array<Mask, WIDTH> transposedBit{};

Wide largeNames = 0;

bool initializeShapes() {
    for (int a = 0; a <= 4; ++a) {
        for (int b = 0; b <= a; ++b) {
            for (int c = 0; c <= b; ++c) {
                for (int d = 0; d <= c; ++d) {
                    int value = shape(a, b, c, d);

                    allShapes.push_back(value);

                    if (isSmall(value)) {
                        smallShapes.push_back(value);
                    }

                    if (displayShape(value)) {
                        displayShapes.push_back(value);
                    }
                }
            }
        }
    }

    std::set<int> supplied;
    bool valid = true;

    for (int index = 0; index < WIDTH; ++index) {
        int value = smallShapeNumber(CUT[index]);

        if (!isSmall(value) ||
            !supplied.insert(value).second) {
            valid = false;
        }

        nameBit[value] = Wide(1) << index;
    }

    int next = WIDTH;

    for (int value : displayShapes) {
        if (!isSmall(value)) {
            nameBit[value] = Wide(1) << next++;
            largeNames |= nameBit[value];
        }
    }

    for (int value : smallShapes) {
        if (value != 0 && value != 1 && !nameBit[value]) {
            valid = false;
        }
    }

    for (int value : allShapes) {
        for (int other : displayShapes) {
            if (contained(other, value)) {
                downward[value] |= nameBit[other];
            }

            if (contained(value, other)) {
                upward[value] |= nameBit[other];
            }
        }
    }

    for (int index = 0; index < WIDTH; ++index) {
        int other = transposeShape(
            smallShapeNumber(CUT[index])
        );

        transposedBit[index] =
            static_cast<Mask>(nameBit[other]);

        if (std::popcount(transposedBit[index]) != 1 ||
            !(transposedBit[index] & FULL)) {
            valid = false;
        }
    }

    return valid &&
           allShapes.size() == 70 &&
           smallShapes.size() == 20 &&
           displayShapes.size() == 50 &&
           std::popcount(largeNames) == 30 &&
           next == 48;
}

Mask names(const std::vector<int>& entries) {
    Mask answer = 0;

    for (int number : entries) {
        answer |= static_cast<Mask>(
            nameBit[smallShapeNumber(number)]
        );
    }

    return answer;
}

Mask transposeMask(Mask value) {
    Mask answer = 0;

    while (value) {
        int index = std::countr_zero(value);
        answer |= transposedBit[index];
        value &= value - 1;
    }

    return answer;
}

// Sign zero denotes a cup turn.
// Sign one denotes a cap turn.
//
// For every last edge and every length, store all possible first
// vertices of chains with that length and sign.

struct Edge {
    Mask starts[2][6]{};
};

struct Order {
    unsigned char sign[MAXIMUM][MAXIMUM][MAXIMUM]{};
    Edge edge[MAXIMUM][MAXIMUM]{};

    int append(int end) {
        Mask four[2]{};
        Mask five[2]{};
        int diagram = 0;

        for (int begin = 0; begin < end; ++begin) {
            Edge& current = edge[begin][end];
            current = Edge{};

            for (int colour = 0; colour < 2; ++colour) {
                current.starts[colour][2] =
                    Mask(1) << begin;
            }

            for (int earlier = 0;
                 earlier < begin; ++earlier) {
                int colour = sign[earlier][begin][end];

                const Edge& previous =
                    edge[earlier][begin];

                if (previous.starts[colour][5]) {
                    return -1;
                }

                for (int length = 3; length <= 5; ++length) {
                    current.starts[colour][length] |=
                        previous.starts[colour][length - 1];
                }
            }

            int rank[2]{1, 1};

            for (int colour = 0; colour < 2; ++colour) {
                for (int length = 3; length <= 5; ++length) {
                    if (current.starts[colour][length]) {
                        rank[colour] = length - 1;
                    }
                }

                four[colour] |= current.starts[colour][4];
                five[colour] |= current.starts[colour][5];
            }

            // With both six-chains prohibited, S2 fails precisely
            // when opposite four- and five-chains share both ends.
            // A five-chain can be shortened internally to four.
            if ((four[0] & five[1]) ||
                (four[1] & five[0])) {
                return -1;
            }

            for (int row = 0; row < rank[1]; ++row) {
                diagram |= lowBits(rank[0]) << (4 * row);
            }
        }

        return diagram;
    }

    bool inspect(int n, std::vector<int>& observed) {
        observed.clear();

        for (int a = 0; a < n; ++a) {
            for (int b = a + 1; b < n; ++b) {
                for (int c = b + 1; c < n; ++c) {
                    for (int d = c + 1; d < n; ++d) {
                        int first = sign[a][b][c];
                        int second = sign[a][b][d];
                        int third = sign[a][c][d];
                        int fourth = sign[b][c][d];

                        int changes =
                            (first != second) +
                            (second != third) +
                            (third != fourth);

                        if (changes > 1) {
                            return false;
                        }
                    }
                }
            }
        }

        for (int end = 0; end < n; ++end) {
            int value = append(end);

            if (value < 0) {
                return false;
            }

            observed.push_back(value);
        }

        return true;
    }
};

struct ExampleResult {
    bool original = false;
    bool rejected = false;
    int distinct = 0;
};

ExampleResult checkExample() {
    std::vector<unsigned> words;

    for (unsigned word = 0; word < 64; ++word) {
        if (std::popcount(word) == 3) {
            words.push_back(word);
        }
    }

    Order order;
    int n = static_cast<int>(words.size());

    for (int a = 0; a < n; ++a) {
        for (int b = a + 1; b < n; ++b) {
            for (int c = b + 1; c < n; ++c) {
                int first = static_cast<int>(
                    std::bit_width(words[a] ^ words[b])
                );

                int second = static_cast<int>(
                    std::bit_width(words[b] ^ words[c])
                );

                order.sign[a][b][c] = first < second;
            }
        }
    }

    ExampleResult result;
    std::vector<int> observed;

    result.original = order.inspect(n, observed);

    std::set<int> actual(observed.begin(), observed.end());
    std::set<int> expected(smallShapes.begin(), smallShapes.end());

    result.distinct = static_cast<int>(actual.size());

    result.original = result.original &&
                      n == 20 && actual == expected;

    // Negative control using the same exact recognition algorithm.
    order.sign[0][1][3] ^= 1;
    result.rejected = !order.inspect(n, observed);

    return result;
}

// ================================================================
// PART C. H1 and H2.
//
// All 2^10 five-point signings are inspected.
// A diagram contained in one already seen can never appear later.
// Consequently the permanent exclusions establish H2 for every
// continuation of an admissible five-point prefix.
// ================================================================

struct InitialResult {
    int examined = 0;
    int legal = 0;
    int failures = 0;
    int diagramFailures = 0;
};

InitialResult checkFivePoints() {
    InitialResult result;
    Order order;
    std::vector<int> observed;

    for (int encoding = 0; encoding < 1024; ++encoding) {
        ++result.examined;
        int index = 0;

        for (int a = 0; a < 5; ++a) {
            for (int b = a + 1; b < 5; ++b) {
                for (int c = b + 1; c < 5; ++c) {
                    order.sign[a][b][c] =
                        (encoding >> index++) & 1;
                }
            }
        }

        if (!order.inspect(5, observed)) {
            continue;
        }

        ++result.legal;

        for (int later = 0; later < 5; ++later) {
            for (int earlier = 0; earlier < later; ++earlier) {
                if (contained(observed[later],
                              observed[earlier])) {
                    ++result.diagramFailures;
                }
            }
        }

        for (int mirror = 0; mirror < 2; ++mirror) {
            std::vector<int> oriented = observed;

            if (mirror) {
                for (int& value : oriented) {
                    value = transposeShape(value);
                }
            }

            auto has = [&](int number) {
                int wanted = smallShapeNumber(number);

                return std::find(
                    oriented.begin(), oriented.end(), wanted
                ) != oriented.end();
            };

            auto blocked = [&](int number) {
                if (has(number)) {
                    return false;
                }

                int wanted = smallShapeNumber(number);

                for (int value : oriented) {
                    if (contained(wanted, value)) {
                        return true;
                    }
                }

                return false;
            };

            bool valid =
                oriented[0] == 0 &&
                oriented[1] == 1 &&
                (has(110) || has(200));

            if (!has(220) && !has(210)) {
                valid = valid && (has(200) || has(111));

                if (!has(300) && !has(111)) {
                    valid = valid &&
                        ((blocked(320) && blocked(310)) ||
                         (blocked(221) && blocked(211)));
                }
            }

            if (!valid) {
                ++result.failures;
            }
        }
    }

    return result;
}

// ================================================================
// PART D. Exact signed-order generation.
//
// An extension by vertex n assigns [i,j,n] in increasing j, then i.
// The first three signs of every quadruple h<i<j<n are known at
// that point. S1 either forces the fourth sign, permits both signs,
// or rejects the partial assignment.
//
// The same generator is used for H3 and the eight-point prefix test.
// ================================================================

struct Enumerator {
    Budget& budget;
    Order order;

    bool hookMode = false;
    int target = -1;
    int prefixLimit = 0;
    int originalEarlier = -1;
    int foundSize = 0;

    std::array<unsigned char, 65536> forbidden{};
    std::array<unsigned char, MAXIMUM> classSign{};
    std::array<int, MAXIMUM> observed{};

    std::array<Wide, 9> counts{};
    std::vector<int> children;

    // The key encodes mandatory and permitted small diagrams.
    // The value bounds the total number of large diagrams.
    std::unordered_map<Wide, int> patterns;

    explicit Enumerator(Budget& supplied)
        : budget(supplied) {}

    void projectChildren() {
        if (children.empty()) {
            return;
        }

        Wide seen = 0;

        for (int index = 0; index < 7; ++index) {
            seen |= nameBit[observed[index]];
        }

        std::sort(children.begin(), children.end());

        children.erase(
            std::unique(children.begin(), children.end()),
            children.end()
        );

        // Any later point, after deleting the intervening points,
        // produces one of the enumerated one-point extensions of
        // this seven-point prefix.
        //
        // Its full diagram contains the diagram in that deletion.
        Wide future = 0;

        for (int value : children) {
            future |= upward[value];
        }

        for (int value : children) {
            Wide mandatory = seen | nameBit[value];

            // No future point can have a diagram contained in the
            // actual eighth diagram.
            Wide permitted =
                mandatory | (future & ~downward[value]);

            Wide key =
                ((mandatory & FULL) << WIDTH) |
                (permitted & FULL);

            int largeCapacity =
                std::popcount(permitted & largeNames);

            auto [where, inserted] =
                patterns.emplace(key, largeCapacity);

            if (!inserted) {
                where->second =
                    std::max(where->second, largeCapacity);
            }
        }
    }

    void extend(int n, int pending) {
        budget.tick();

        if (foundSize) {
            return;
        }

        if (hookMode) {
            // Temporarily insert the distinguished target point
            // v directly after the current prefix.
            //
            // Every genuine continuation has this induced suborder.
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    order.sign[i][j][n] = classSign[j];
                }
            }

            int provisional = order.append(n);

            if (provisional < 0 ||
                !contained(provisional, target)) {
                return;
            }

            if (provisional == target && pending < 0) {
                std::vector<int> replay;

                bool valid = order.inspect(n + 1, replay);

                valid = valid &&
                        !replay.empty() &&
                        replay.back() == target;

                if (valid && originalEarlier >= 0) {
                    valid = std::find(
                        replay.begin(),
                        replay.end(),
                        originalEarlier
                    ) != replay.end();
                }

                for (int value : replay) {
                    if (forbidden[value]) {
                        valid = false;
                    }
                }

                // An implementation disagreement must never be
                // converted into an exclusion.
                if (!valid || n + 1 < 5) {
                    throw Expired{};
                }

                foundSize = n + 1;
                return;
            }

            if (n >= prefixLimit) {
                return;
            }
        } else if (n == 7) {
            children.clear();
        }

        int alternatives = hookMode && n > 0 ? 2 : 1;

        for (int colour = 0;
             colour < alternatives; ++colour) {
            classSign[n] =
                static_cast<unsigned char>(colour);

            fillColumn(n, 1, 0, pending);

            if (foundSize) {
                return;
            }
        }

        if (!hookMode && n == 7) {
            projectChildren();
        }
    }

    void fillColumn(int n, int j, int i, int pending) {
        budget.tick();

        if (foundSize) {
            return;
        }

        if (j >= n) {
            int value = order.append(n);

            if (value < 0) {
                return;
            }

            observed[n] = value;

            if (hookMode) {
                if (forbidden[value] ||
                    contained(target, value)) {
                    return;
                }

                int remaining = pending;

                if (value == remaining) {
                    remaining = -1;
                } else if (
                    remaining >= 0 &&
                    contained(remaining, value)
                ) {
                    return;
                }

                extend(n + 1, remaining);
            } else {
                if (!displayShape(value)) {
                    return;
                }

                ++counts[n + 1];

                if (n == 7) {
                    children.push_back(value);
                } else {
                    extend(n + 1, -1);
                }
            }

            return;
        }

        unsigned options = 3;

        // The H3 targets lack cell (2,2).
        //
        // Therefore, for each fixed j, all [i,j,v] have one sign.
        // Otherwise the edge jv would have both ranks at least two.
        //
        // If the classes at j and n differ, S1 on i<j<n<v
        // forces [i,j,n] to be the class at j.
        if (hookMode && classSign[j] != classSign[n]) {
            options = 1u << classSign[j];
        }

        for (int h = 0; h < i; ++h) {
            int first = order.sign[h][i][j];
            int second = order.sign[h][i][n];
            int third = order.sign[h][j][n];

            if (first != second && second != third) {
                return;
            }

            if (first != third) {
                options &= 1u << third;

                if (!options) {
                    return;
                }
            }
        }

        for (int colour = 0; colour < 2; ++colour) {
            if (!(options & (1u << colour))) {
                continue;
            }

            order.sign[i][j][n] =
                static_cast<unsigned char>(colour);

            if (i + 1 < j) {
                fillColumn(n, j, i + 1, pending);
            } else {
                fillColumn(n, j + 1, 0, pending);
            }

            if (foundSize) {
                return;
            }
        }
    }
};

struct HookResult {
    std::string status;
    int bound = 0;
    int witness = 0;
    Wide operations = 0;
};

HookResult checkHook(const Rule& rule,
                     int lastNumber,
                     bool mirror,
                     int seconds,
                     int restrictedBound = -1) {
    Budget budget(seconds);
    Enumerator search(budget);
    HookResult result;

    auto convert = [&](int number) {
        int value = smallShapeNumber(number);
        return mirror ? transposeShape(value) : value;
    };

    search.hookMode = true;
    search.target = convert(lastNumber);

    for (int number : rule.absent) {
        search.forbidden[convert(number)] = 1;
    }

    for (int number : rule.present) {
        if (number != lastNumber) {
            search.originalEarlier = convert(number);
        }
    }

    // By the rank-pair argument B2, distinct points have distinct
    // diagrams and an earlier diagram cannot contain the target.
    // Counting all available earlier diagrams yields a finite,
    // rigorous search bound independent of the original order size.
    for (int value : allShapes) {
        if (!search.forbidden[value] &&
            !contained(search.target, value)) {
            ++search.prefixLimit;
        }
    }

    if (restrictedBound >= 0) {
        search.prefixLimit =
            std::min(search.prefixLimit, restrictedBound);
    }

    result.bound = search.prefixLimit;

    if (search.prefixLimit >= MAXIMUM ||
        (search.target & (1 << 5))) {
        result.status = "UNSUPPORTED";
        return result;
    }

    try {
        budget.check();
        search.extend(0, search.originalEarlier);

        result.witness = search.foundSize;
        result.status =
            search.foundSize ? "WITNESS" : "EXCLUDED";
    } catch (const Expired&) {
        result.status = "UNKNOWN";
    }

    result.operations = budget.operations;

    return result;
}

struct HardSummary {
    int queries = 0;
    int excluded = 0;
    int witnesses = 0;
    int unknown = 0;
    std::string detail;
};

HardSummary checkHardRules() {
    HardSummary summary;
    std::ostringstream detail;

    for (std::size_t index = 0;
         index < HARD_RULES.size(); ++index) {
        const Rule& rule = HARD_RULES[index];

        for (int mirror = 0; mirror < 2; ++mirror) {
            // H3(A) has two required diagrams. Either can be later.
            for (int last : rule.present) {
                HookResult result = checkHook(
                    rule, last, mirror != 0, 9
                );

                ++summary.queries;

                if (result.status == "EXCLUDED") {
                    ++summary.excluded;
                } else if (result.status == "WITNESS") {
                    ++summary.witnesses;
                } else {
                    ++summary.unknown;
                }

                detail << char('A' + index);

                if (mirror) {
                    detail << "T";
                }

                detail << "/" << last
                       << "=" << result.status
                       << "(bound=" << result.bound
                       << ",witness=" << result.witness
                       << ",calls=" << result.operations
                       << ") ";
            }
        }
    }

    summary.detail = detail.str();
    return summary;
}

// ================================================================
// PART E. Exhaustive admissible prefix projection.
//
// A partial traversal produces no usable upper bounds.
// ================================================================

struct PrefixResult {
    bool complete = false;
    bool crossCheckFailed = false;
    std::array<Wide, 9> counts{};
    Wide signatures = 0;
    Wide operations = 0;
    std::vector<int> capacity;

    PrefixResult() : capacity(MASK_COUNT, -1) {}
};

PrefixResult checkPrefixes(int independentFiveCount) {
    PrefixResult result;
    Budget budget(150);
    Enumerator search(budget);

    try {
        budget.check();
        search.extend(0, -1);

        result.counts = search.counts;
        result.signatures = search.patterns.size();

        if (result.counts[5] !=
            static_cast<Wide>(independentFiveCount)) {
            result.crossCheckFailed = true;
            result.operations = budget.operations;
            return result;
        }

        // Expand the intervals of possible small-diagram masks.
        // No actual existence is inferred from allowing a mask.
        for (const auto& entry : search.patterns) {
            Mask mandatory =
                static_cast<Mask>(entry.first >> WIDTH);

            Mask permitted =
                static_cast<Mask>(entry.first & FULL);

            Mask optional = permitted & ~mandatory;
            Mask extra = optional;

            for (;;) {
                budget.tick();

                Mask used = mandatory | extra;

                result.capacity[used] =
                    std::max(result.capacity[used], entry.second);

                if (!extra) {
                    break;
                }

                extra = (extra - 1) & optional;
            }
        }

        result.complete = true;
    } catch (const Expired&) {
        std::fill(
            result.capacity.begin(),
            result.capacity.end(),
            -1
        );

        result.complete = false;
    }

    result.operations = budget.operations;
    return result;
}

// ================================================================
// PART F. Reconstruct the two cut lists.
//
// The previous compilation failure arose from a data member named
// pair hiding std::pair in a template declaration.
//
// Here each exclusion has an explicit named structure. There is
// no such member and no unqualified standard-library type.
// ================================================================

struct Exclusion {
    Mask absent;
    Mask present;
};

struct MissingRules {
    std::vector<Exclusion> exclusions;

    MissingRules() {
        // H1.
        exclusions.push_back({
            names({110, 200}), 0
        });

        // H2, first assertion.
        exclusions.push_back({
            names({220, 210, 200, 111}), 0
        });

        // H2, second assertion.
        // A violation has at least one used name from each pair.
        for (int left : {320, 310}) {
            for (int right : {221, 211}) {
                exclusions.push_back({
                    names({220, 210, 300, 111}),
                    names({left, right})
                });
            }
        }

        // H3.
        for (const Rule& rule : HARD_RULES) {
            exclusions.push_back({
                names(rule.absent),
                names(rule.present)
            });
        }
    }

    bool allowed(Mask missing) const {
        for (const Exclusion& rule : exclusions) {
            if ((missing & rule.absent) == rule.absent &&
                (missing & rule.present) == 0) {
                return false;
            }
        }

        return true;
    }
};

Mask firstMissing(Mask missing, int length) {
    Mask selected = 0;

    for (int index = 0; index < length; ++index) {
        Mask first = missing & (Mask(0) - missing);
        selected |= first;
        missing ^= first;
    }

    return selected;
}

struct CutRow {
    int raw = 0;
    int originalOnly = 0;
    int bothOrientations = 0;
    int prefixPossible = 0;
    int retainedClosedByPrefix = 0;
    int jointlyPossible = 0;
    Mask example = 0;
};

struct CutResult {
    CutRow weightLow;
    CutRow weightHigh;
    int missingSets = 0;
    int masksExamined = 0;
    int masksExcluded = 0;
};

CutResult reconstructCuts(const PrefixResult& prefix) {
    CutResult result;
    MissingRules rules;

    std::vector<unsigned char> flags(MASK_COUNT, 0);

    for (Mask missing = 0; missing <= FULL; ++missing) {
        Mask used = FULL ^ missing;

        int absentCount = std::popcount(missing);
        int smallCount = 2 + std::popcount(used);

        if (prefix.complete) {
            ++result.masksExamined;

            // For a display, n = smallCount + largeCount.
            // The two inequalities give these lower bounds on
            // the number of required large diagrams.
            int need = std::max(
                27 - smallCount,
                41 - 2 * smallCount
            );

            if (prefix.capacity[used] < need) {
                ++result.masksExcluded;
            }
        }

        if (absentCount < 5) {
            continue;
        }

        int length = absentCount == 5 ? 5 : 6;

        Mask key = firstMissing(missing, length);

        flags[key] |= 1;

        if (absentCount <= 17) {
            ++result.missingSets;
        }

        bool original = rules.allowed(missing);

        bool both = original &&
                    rules.allowed(transposeMask(missing));

        if (original) {
            flags[key] |= 2;
        }

        if (both) {
            flags[key] |= 4;
        }

        if (prefix.complete) {
            int weight = length == 5 ? 42 : 41;

            int need = std::max(
                27 - smallCount,
                weight - 2 * smallCount
            );

            if (prefix.capacity[used] >= need) {
                flags[key] |= 8;

                if (both) {
                    flags[key] |= 16;
                }
            }
        }
    }

    for (Mask key = 0; key <= FULL; ++key) {
        unsigned char value = flags[key];

        if (!(value & 1)) {
            continue;
        }

        CutRow& row = std::popcount(key) == 5
                    ? result.weightHigh
                    : result.weightLow;

        ++row.raw;

        if (value & 2) {
            ++row.originalOnly;
        }

        if (value & 4) {
            ++row.bothOrientations;
        }

        if (prefix.complete) {
            if (value & 8) {
                ++row.prefixPossible;
            }

            // No completion of this position survived the
            // independent prefix relaxation.
            if ((value & 4) && !(value & 8)) {
                ++row.retainedClosedByPrefix;

                if (!row.example) {
                    row.example = key;
                }
            }

            if (value & 16) {
                ++row.jointlyPossible;
            }
        }
    }

    return result;
}

std::string describeMask(Mask value) {
    std::ostringstream result;
    result << "[";

    bool initial = true;

    for (int index = 0; index < WIDTH; ++index) {
        if (value & (Mask(1) << index)) {
            if (!initial) {
                result << ",";
            }

            initial = false;
            result << CUT[index];
        }
    }

    result << "]";
    return result.str();
}

// ================================================================
// PART G. The numerical two-sided reduction and case cardinalities.
// ================================================================

bool dominates(const Profile& actual,
               const Profile& required) {
    for (int index = 0; index < 4; ++index) {
        if (actual[index] < required[index]) {
            return false;
        }
    }

    return true;
}

struct CoverResult {
    int profiles = 0;
    int uncovered = 0;
    Profile firstGap{};
};

CoverResult verifyCover(const std::vector<Profile>& requirements) {
    CoverResult result;

    for (int right = 15; right <= 20; ++right) {
        for (int left = right; left <= 20; ++left) {
            int middle = 41 - left - right;

            for (int minor = 0;
                 minor <= middle / 2; ++minor) {
                int major = middle - minor;

                Profile actual{left, right, major, minor};

                ++result.profiles;

                bool covered = false;

                for (const auto& required : requirements) {
                    if (dominates(actual, required)) {
                        covered = true;
                        break;
                    }
                }

                if (!covered) {
                    if (!result.uncovered) {
                        result.firstGap = actual;
                    }

                    ++result.uncovered;
                }
            }
        }
    }

    return result;
}

std::string profileText(const Profile& value) {
    std::ostringstream result;

    result << "("
           << value[0] << ","
           << value[1] << ","
           << value[2] << ","
           << value[3] << ")";

    return result.str();
}

std::vector<Wide> twoSideCounts() {
    Wide choices[2][21]{};

    Mask thirdAlternatives = names({110, 200});

    for (Mask missing = 0; missing <= FULL; ++missing) {
        int size = 20 - std::popcount(missing);

        ++choices[0][size];

        if ((missing & thirdAlternatives) != thirdAlternatives) {
            ++choices[1][size];
        }
    }

    std::vector<Wide> result;

    for (const auto& type : TYPES) {
        int restricted = type[2] > 0;

        result.push_back(
            choices[restricted][type[0]] *
            choices[restricted][type[1]]
        );
    }

    return result;
}

// ================================================================
// PART H. Direct rank bounds for subfamilies of the principal claims.
//
// For an edge its two ranks are positive. An earlier point cannot
// contain the rank pair of an outgoing edge in its incoming diagram.
//
// To see this, take an incoming edge witnessing both coordinates.
// The sign of the connecting triple would extend one of those ranks,
// contradicting the definition of the outgoing pair.
//
// Thus distinct points have distinct diagrams. An allowed board of
// rank pairs gives an upper bound equal to its number of Ferrers
// subdiagrams. The recursion below counts them directly.
// ================================================================

int rectangle(int width, int height) {
    if (height == 0) {
        return 1;
    }

    int count = 0;

    for (int first = 0; first <= width; ++first) {
        count += rectangle(first, height - 1);
    }

    return count;
}

int countSubdiagrams(const std::vector<int>& widths,
                     int row,
                     int previousWidth) {
    if (row == static_cast<int>(widths.size())) {
        return 1;
    }

    int count = 0;
    int limit = std::min(previousWidth, widths[row]);

    for (int width = 0; width <= limit; ++width) {
        count += countSubdiagrams(widths, row + 1, width);
    }

    return count;
}

// Suppose a fixed positive chain A of size anchorSize precedes B,
// and every b in B separately extends all of A positively.
//
// No uniformity is imposed on triples having just one point in A.
//
// For an edge yz of B, let r and t be its outgoing positive and
// negative ranks in edges. For each anchor vertex of index i:
//
// If [A_i,y,z] is positive, the first i anchors concatenate with
// the positive chain of r+1 vertices.
//
// If [A_i,y,z] is negative, prepend A_i to the negative chain.
// Its final point w also extends A positively. Hence a positive
// chain A_i,...,A_last,w and the negative chain have equal ends.
// S2 bounds their combined lengths by eight.
//
// Enumerating all sign patterns for these turns gives an allowed
// rank board. Counting its subdiagrams bounds all of B.
//
// For ordinary points ordered by increasing x, the same chain
// arguments hold with both chain lengths bounded by six when a
// convex heptagon is absent. Opposite chains with equal endpoints
// form the lower and upper boundaries of a convex polygon.

struct AnchorResult {
    int tested = 0;
    int permittedPairs = 0;
    int upperBound = 0;
    std::vector<int> widths;
};

AnchorResult checkAnchors(int chainLimit, int anchorSize) {
    AnchorResult result;

    result.widths.assign(chainLimit - 1, 0);

    for (int positive = 1;
         positive < chainLimit; ++positive) {
        for (int negative = 1;
             negative < chainLimit; ++negative) {
            bool possible = false;

            for (int pattern = 0;
                 pattern < (1 << anchorSize); ++pattern) {
                ++result.tested;

                bool valid = true;
                bool seenNegative = false;

                for (int index = 1; index <= anchorSize; ++index) {
                    bool isNegative =
                        (pattern >> (index - 1)) & 1;

                    if (!isNegative) {
                        // Two anchor vertices and y,z have first
                        // two signs positive. S1 prohibits a later
                        // return to positive after a negative.
                        if (seenNegative) {
                            valid = false;
                        }

                        if (index + positive + 1 > chainLimit) {
                            valid = false;
                        }
                    } else {
                        seenNegative = true;

                        int negativeLength = negative + 2;

                        int positiveLength =
                            anchorSize - index + 2;

                        if (negativeLength > chainLimit ||
                            negativeLength + positiveLength > 8) {
                            valid = false;
                        }
                    }
                }

                if (valid) {
                    possible = true;
                }
            }

            if (possible) {
                ++result.permittedPairs;

                result.widths[negative - 1] = std::max(
                    result.widths[negative - 1], positive
                );
            }
        }
    }

    // Take the downward closure even if a changed calculation
    // produces an allowed set that is not Ferrers-shaped.
    for (int index = static_cast<int>(result.widths.size()) - 2;
         index >= 0; --index) {
        result.widths[index] = std::max(
            result.widths[index],
            result.widths[index + 1]
        );
    }

    result.upperBound = countSubdiagrams(
        result.widths, 0, chainLimit - 1
    );

    return result;
}

// A separate family consists of two nonempty consecutive blocks
// A,B whose triples AAB all have one sign and whose triples ABB
// all have one sign. Those two signs can agree or differ.
//
// For either sign the longest crossing chain can take a longest
// chain from a block if its mixed sign agrees, and otherwise one
// vertex from that block.
//
// Opposite crossing chains can be chosen with the same endpoints.
// This yields both the individual chain limit and S2.

struct SplitResult {
    int maximum = 0;
    int considered = 0;
    int surviving = 0;
};

SplitResult checkSplits(int chainLimit, int minimumSide) {
    SplitResult result;

    for (int a = 1; a <= chainLimit; ++a) {
        for (int b = 1; b <= chainLimit; ++b) {
            if ((a == 1) != (b == 1)) {
                continue;
            }

            int left = rectangle(a - 1, b - 1);

            if (left < minimumSide) {
                continue;
            }

            for (int c = 1; c <= chainLimit; ++c) {
                for (int d = 1; d <= chainLimit; ++d) {
                    if ((c == 1) != (d == 1)) {
                        continue;
                    }

                    int right = rectangle(c - 1, d - 1);

                    if (right < minimumSide) {
                        continue;
                    }

                    for (int first = 0; first < 2; ++first) {
                        for (int second = 0;
                             second < 2; ++second) {
                            ++result.considered;

                            int positive =
                                (first == 0 ? a : 1) +
                                (second == 0 ? c : 1);

                            int negative =
                                (first == 1 ? b : 1) +
                                (second == 1 ? d : 1);

                            if (positive > chainLimit ||
                                negative > chainLimit ||
                                positive + negative > 8) {
                                continue;
                            }

                            ++result.surviving;

                            result.maximum = std::max(
                                result.maximum, left + right
                            );
                        }
                    }
                }
            }
        }
    }

    return result;
}

struct MiddleResult {
    int limit = 0;
    int total = 0;
    int excluded = 0;
};

MiddleResult checkMiddleCounts() {
    MiddleResult result;

    // A four-cap between two middle cup points could be extended
    // negatively at both ends using the neighboring vertices of
    // their witnessing five-cups. A positive turn at either end
    // would instead produce a six-cup.
    //
    // Thus a four-cap between such points is impossible.
    // Their induced order has rank bounds four and two.
    // Exchanging signs proves the other case.

    result.limit = rectangle(4, 2);

    for (int right = 4; right <= 20; ++right) {
        for (int left = right; left <= 20; ++left) {
            int middle = 41 - left - right;

            for (int minor = 0;
                 minor <= middle / 2; ++minor) {
                int major = middle - minor;

                ++result.total;

                if (major > result.limit ||
                    minor > result.limit) {
                    ++result.excluded;
                }
            }
        }
    }

    return result;
}

// ================================================================
// PART I. Reporting.
// ================================================================

std::string jsonString(const std::string& value) {
    std::ostringstream output;

    output << '"';

    for (unsigned char ch : value) {
        switch (ch) {
            case '"':
                output << "\\\"";
                break;
            case '\\':
                output << "\\\\";
                break;
            case '\n':
                output << "\\n";
                break;
            case '\r':
                output << "\\r";
                break;
            case '\t':
                output << "\\t";
                break;
            default:
                if (ch < 32) {
                    output << "\\u"
                           << std::hex
                           << std::setw(4)
                           << std::setfill('0')
                           << int(ch)
                           << std::dec;
                } else {
                    output << static_cast<char>(ch);
                }
        }
    }

    output << '"';

    return output.str();
}

std::string join(const std::vector<std::string>& parts) {
    std::ostringstream result;

    for (std::size_t index = 0;
         index < parts.size(); ++index) {
        if (index) {
            result << ". ";
        }

        result << parts[index];
    }

    return result.str();
}

template<class Range>
std::string listText(const Range& values) {
    std::ostringstream result;

    result << "[";

    bool first = true;

    for (const auto& value : values) {
        if (!first) {
            result << ",";
        }

        first = false;
        result << value;
    }

    result << "]";
    return result.str();
}

bool validDigest(const std::string& value) {
    return value.size() == 64 &&
           value.find_first_not_of(
               "0123456789abcdefABCDEF"
           ) == std::string::npos;
}

void printGeometry(std::ostringstream& numbers,
                   const std::string& label,
                   const geometry::Report& report) {
    numbers << label
            << "_size=" << report.size
            << " general_position=" << report.generalPosition
            << " six_subsets=" << report.subsets
            << " convex_hexagons=" << report.hexagons
            << " hexagon_enumeration_complete="
            << report.hexagonsComplete
            << " old_heptagon=" << report.oldSeven
            << " line_intervals_sides_tested="
            << report.testedSides
            << " lines_finished=" << report.linesFinished
            << " sweep_complete=" << report.complete
            << " uncovered_cell=" << report.gap
            << " gap_line=" << report.gapLine
            << " timeout=" << report.timedOut
            << ". ";
}

void printCut(std::ostringstream& numbers,
              const std::string& label,
              const CutRow& row,
              bool complete) {
    numbers << label
            << "_raw=" << row.raw
            << " original_rules=" << row.originalOnly
            << " both_orientations=" << row.bothOrientations;

    if (complete) {
        numbers << " prefix_possible=" << row.prefixPossible
                << " retained_excluded_by_prefix="
                << row.retainedClosedByPrefix
                << " jointly_possible=" << row.jointlyPossible;

        if (row.example) {
            numbers << " example_excluded_position="
                    << describeMask(row.example);
        }
    }

    numbers << ". ";
}

int main() {
    started = Clock::now();

    // The environment allows 540 seconds.
    // Reserve substantial margin for startup and reporting.
    globalDeadline = started + std::chrono::seconds(420);

    std::vector<std::string> checked;
    std::vector<std::string> unchecked;
    std::vector<std::string> discrepancies;

    std::ostringstream numbers;
    numbers << std::boolalpha;

    // ------------------------------------------------------------
    // Direct geometric verification and its shifted negative control.
    // ------------------------------------------------------------

    std::vector<geometry::Point> frame =
        geometry::constructFrame();

    geometry::Report planar = geometry::sweep(frame, 85);

    printGeometry(numbers, "frame", planar);

    bool frameValid =
        frame.size() == 32 &&
        planar.generalPosition &&
        planar.hexagonsComplete &&
        !planar.oldSeven;

    if (frameValid) {
        checked.push_back(
            "Constructed an integer 32-point configuration and "
            "exhaustively verified general position and absence "
            "of a convex heptagon"
        );
    } else {
        unchecked.push_back(
            "The 32-point construction did not pass all intended "
            "geometric checks"
        );
    }

    bool saturation =
        frameValid &&
        planar.complete &&
        !planar.gap;

    if (saturation) {
        checked.push_back(
            "Exhausted the pair-line arrangement of the constructed "
            "32-point configuration and established that every "
            "general-position extension by one point creates a "
            "convex heptagon. This proves the 56-point claim for "
            "every set containing an invertible affine image of "
            "that configuration"
        );
    } else if (planar.gap) {
        unchecked.push_back(
            "The geometric sweep found an uncovered extension "
            "cell for the 32-point frame. Such a cell alone does "
            "not contradict the 56-point claim"
        );
    } else {
        unchecked.push_back(
            "The universal one-point extension test for the "
            "32-point frame was unfinished"
        );
    }

    // Remove one old point. If the original 32-point frame is
    // heptagon-free, the deleted point supplies a placement that
    // must escape the 31-point version of the extension test.
    std::vector<geometry::Point> reducedFrame = frame;

    if (!reducedFrame.empty()) {
        reducedFrame.pop_back();
    }

    geometry::Report planarControl =
        geometry::sweep(reducedFrame, 55);

    printGeometry(numbers, "shifted_frame", planarControl);

    bool geometricControl =
        frameValid &&
        planarControl.generalPosition &&
        planarControl.hexagonsComplete &&
        !planarControl.oldSeven &&
        planarControl.gap;

    // ------------------------------------------------------------
    // Exact diagram inventory and primitive checks.
    // ------------------------------------------------------------

    bool catalogueOK = initializeShapes();

    numbers << "diagrams=" << allShapes.size()
            << " small=" << smallShapes.size()
            << " display=" << displayShapes.size()
            << " large_display=" << std::popcount(largeNames)
            << " catalogue_valid=" << catalogueOK
            << ". ";

    if (catalogueOK) {
        checked.push_back(
            "Enumerated the rank diagrams and checked the "
            "paper's ordered list of small names"
        );
    } else {
        discrepancies.push_back(
            "The enumerated diagrams disagree with the stated "
            "catalogue"
        );
    }

    ExampleResult example = checkExample();

    numbers << "twenty_point_example=" << example.original
            << " distinct_diagrams=" << example.distinct
            << " single_sign_corruption_rejected="
            << example.rejected
            << ". ";

    if (example.original) {
        checked.push_back(
            "Verified a constructed signed order realizing all "
            "20 small diagrams"
        );
    }

    InitialResult initial = checkFivePoints();

    bool initialOK =
        initial.examined == 1024 &&
        initial.legal > 0 &&
        initial.failures == 0 &&
        initial.diagramFailures == 0;

    numbers << "five_point_signings=" << initial.examined
            << " legal=" << initial.legal
            << " H1_H2_violations=" << initial.failures
            << " diagram_order_violations="
            << initial.diagramFailures
            << ". ";

    if (initialOK) {
        checked.push_back(
            "Exhausted all five-point signings for H1 and H2 "
            "and their transposes, including permanent diagram "
            "obstructions to later continuations"
        );
    } else {
        discrepancies.push_back(
            "The five-point calculation did not establish the "
            "stated initial diagram rules"
        );
    }

    // ------------------------------------------------------------
    // Direct rank-board and split exclusions.
    // ------------------------------------------------------------

    AnchorResult geometricAnchor = checkAnchors(6, 5);
    AnchorResult signedAnchor = checkAnchors(5, 4);

    numbers << "planar_anchor_patterns="
            << geometricAnchor.tested
            << " permitted_rank_pairs="
            << geometricAnchor.permittedPairs
            << " board=" << listText(geometricAnchor.widths)
            << " continuation_ceiling="
            << geometricAnchor.upperBound
            << ". ";

    numbers << "signed_anchor_patterns="
            << signedAnchor.tested
            << " permitted_rank_pairs="
            << signedAnchor.permittedPairs
            << " board=" << listText(signedAnchor.widths)
            << " continuation_ceiling="
            << signedAnchor.upperBound
            << ". ";

    if (geometricAnchor.permittedPairs > 0 &&
        geometricAnchor.upperBound < 43) {
        checked.push_back(
            "Established the heptagon conclusion for every "
            "56-point set with a projection in which a five-point "
            "cup or cap has at least 43 later points each separately "
            "extending that chain with the same sign"
        );
    } else {
        unchecked.push_back(
            "The planar anchored rank board did not establish "
            "the proposed 43-continuation exclusion"
        );
    }

    if (signedAnchor.permittedPairs > 0 &&
        signedAnchor.upperBound < 15) {
        checked.push_back(
            "Excluded every signed order without six-cups "
            "containing a four-chain with at least 15 later "
            "same-sign individual extensions"
        );
    }

    SplitResult signedSplit = checkSplits(5, 1);
    SplitResult balancedSigned = checkSplits(5, 6);
    SplitResult planarSplit = checkSplits(6, 7);

    numbers << "signed_uniform_split_ceiling="
            << signedSplit.maximum
            << " profiles=" << signedSplit.considered
            << " survivors=" << signedSplit.surviving
            << " balanced_signed_ceiling="
            << balancedSigned.maximum
            << " planar_uniform_split_ceiling="
            << planarSplit.maximum
            << " planar_profiles=" << planarSplit.considered
            << " planar_survivors=" << planarSplit.surviving
            << ". ";

    if (signedSplit.surviving > 0 &&
        signedSplit.maximum <= 40) {
        checked.push_back(
            "Excluded all 41-point signed orders without "
            "six-cups admitting two nonempty consecutive blocks "
            "with constant AAB and ABB signs separately"
        );
    }

    if (balancedSigned.surviving > 0 &&
        balancedSigned.maximum < 31) {
        checked.push_back(
            "Excluded 31-point signed suborders of that form "
            "when both blocks have at least six points"
        );
    }

    if (planarSplit.surviving > 0 &&
        planarSplit.maximum < 43) {
        checked.push_back(
            "Established the geometric conclusion for every "
            "56-point set containing a projected 43-point subset "
            "with two consecutive blocks of at least seven points "
            "and constant mixed triple signs separately"
        );
    }

    MiddleResult middle = checkMiddleCounts();

    numbers << "middle_single_sign_limit=" << middle.limit
            << " normalized_41_profiles=" << middle.total
            << " excluded_by_middle_bound=" << middle.excluded
            << ". ";

    if (middle.excluded > 0) {
        checked.push_back(
            "Excluded the recorded 41-point profiles by the "
            "independent diagram bound for middle points of "
            "one sign"
        );
    }

    // ------------------------------------------------------------
    // Numerical reduction and negative control by deleting a type.
    // ------------------------------------------------------------

    CoverResult cover = verifyCover(TYPES);

    std::vector<Profile> damagedTypes = TYPES;
    damagedTypes.pop_back();

    CoverResult damaged = verifyCover(damagedTypes);

    bool coverageOK =
        cover.profiles == 78 &&
        cover.uncovered == 0;

    bool coverControl =
        coverageOK && damaged.uncovered > 0;

    numbers << "two_side_profiles=" << cover.profiles
            << " uncovered=" << cover.uncovered
            << " uncovered_after_deleting_type="
            << damaged.uncovered;

    if (damaged.uncovered) {
        numbers << " damaged_cover_witness="
                << profileText(damaged.firstGap);
    }

    numbers << ". ";

    if (coverageOK) {
        checked.push_back(
            "Exhausted the normalized 41-point profiles with "
            "15 through 20 points on the smaller side and "
            "verified domination by the five listed types"
        );
    } else {
        discrepancies.push_back(
            "The 78-profile coverage assertion disagrees with "
            "enumeration"
        );
    }

    const std::vector<Wide> printedCases = {
        9363600ULL,
        1217216ULL,
        64128064ULL,
        23543520ULL,
        6406400ULL
    };

    std::vector<Wide> actualCases = twoSideCounts();

    numbers << "two_side_cases=" << listText(actualCases)
            << " expected=" << listText(printedCases)
            << ". ";

    if (actualCases == printedCases) {
        checked.push_back(
            "Recomputed each of the five two-sided case "
            "cardinalities from the diagram choices"
        );
    } else {
        discrepancies.push_back(
            "The two-sided case cardinalities disagree with "
            "the printed table"
        );
    }

    // ------------------------------------------------------------
    // Exact H3 searches and their weakened-hypothesis control.
    // ------------------------------------------------------------

    Rule weakenedRule{{}, {211}};

    HookResult weakened = checkHook(
        weakenedRule, 211, false, 5, 4
    );

    bool hookControl =
        weakened.status == "WITNESS" &&
        weakened.witness == 5;

    numbers << "weakened_H3_B=" << weakened.status
            << " weakened_witness_size=" << weakened.witness
            << ". ";

    HardSummary hard = checkHardRules();

    numbers << "H3_queries=" << hard.queries
            << " excluded=" << hard.excluded
            << " witnesses=" << hard.witnesses
            << " unknown=" << hard.unknown
            << ". " << hard.detail << ". ";

    if (hard.queries == 10 && hard.excluded == 10) {
        checked.push_back(
            "Exhaustively excluded H3(A-D) and their transposes "
            "for all lengths using finite diagram bounds and "
            "exact signed-order generation"
        );
    } else {
        if (hard.excluded > 0) {
            checked.push_back(
                "Completed the individual H3 exclusions marked "
                "EXCLUDED in the numerical report"
            );
        }

        if (hard.unknown > 0) {
            unchecked.push_back(
                "Some oriented H3 searches were unfinished or "
                "unsupported and provide no independent exclusion"
            );
        }

        if (hard.witnesses > 0) {
            discrepancies.push_back(
                "An independently recognized signed-order "
                "witness contradicts an H3 exclusion"
            );
        }
    }

    // ------------------------------------------------------------
    // Eight-point prefixes and the full small-name mask universe.
    // ------------------------------------------------------------

    PrefixResult prefix = checkPrefixes(initial.legal);

    numbers << "prefix_complete=" << prefix.complete
            << " prefix_cross_check_failed="
            << prefix.crossCheckFailed
            << " prefix_operations=" << prefix.operations;

    if (prefix.complete) {
        numbers << " display_prefix_counts=[";

        for (int length = 1; length <= 8; ++length) {
            if (length > 1) {
                numbers << ",";
            }

            numbers << prefix.counts[length];
        }

        numbers << "] signatures=" << prefix.signatures;

        checked.push_back(
            "Exhausted display-compatible prefixes through eight "
            "points and projected all one-point extensions of "
            "each seven-point prefix onto possible full diagram "
            "masks"
        );
    } else {
        unchecked.push_back(
            "The eight-point prefix calculation was unfinished "
            "or failed its independent five-point cross-check. "
            "Its partial bounds were discarded"
        );
    }

    if (prefix.crossCheckFailed) {
        discrepancies.push_back(
            "The independent five-point and recursive "
            "enumerations disagree"
        );
    }

    numbers << ". ";

    CutResult cuts = reconstructCuts(prefix);

    printCut(numbers, "weight_41",
             cuts.weightLow, prefix.complete);

    printCut(numbers, "weight_42",
             cuts.weightHigh, prefix.complete);

    numbers << "unused_name_sets_examined="
            << cuts.missingSets << ". ";

    bool cutsOK =
        cuts.weightLow.raw == 18564 &&
        cuts.weightHigh.raw == 8568 &&
        cuts.weightLow.originalOnly == 16203 &&
        cuts.weightHigh.originalOnly == 7861 &&
        cuts.weightLow.bothOrientations == 15960 &&
        cuts.weightHigh.bothOrientations == 7793;

    if (cutsOK) {
        checked.push_back(
            "Reconstructed the raw cut sizes and the retained "
            "position counts with the stated exclusion rules "
            "both before and after transposition"
        );
    } else {
        discrepancies.push_back(
            "At least one reconstructed cut cardinality "
            "differs from the paper"
        );
    }

    if (prefix.complete) {
        numbers << "display_masks_examined="
                << cuts.masksExamined
                << " independently_excluded="
                << cuts.masksExcluded
                << ". ";

        if (cuts.masksExcluded > 0) {
            checked.push_back(
                "Independently excluded the recorded full "
                "small-diagram masks for displays with n at "
                "least 27 and n+u at least 41"
            );
        }

        int additional =
            cuts.weightLow.retainedClosedByPrefix +
            cuts.weightHigh.retainedClosedByPrefix;

        if (additional > 0) {
            checked.push_back(
                "Independently excluded the recorded retained "
                "positions for which every completion fails "
                "the prefix relaxation"
            );
        }
    }

    // ------------------------------------------------------------
    // Check the arithmetic of the printed computational records.
    // No certificate replay is inferred from these sums.
    // ------------------------------------------------------------

    const std::array<Wide, 7> rows = {
        27759ULL,
        11314ULL,
        1557ULL,
        18ULL,
        6125ULL,
        2314ULL,
        539ULL
    };

    const std::array<Wide, 7> steps = {
        29975835186ULL,
        13154741586ULL,
        148114965ULL,
        10970776ULL,
[line removed by the publishing filter]
        480742810ULL,
        84271214ULL
    };

    Wide rowTotal = std::accumulate(
        rows.begin(), rows.end(), Wide(0)
    );

    Wide stepTotal = std::accumulate(
        steps.begin(), steps.end(), Wide(0)
    );

    Wide twoSideRows = std::accumulate(
        rows.begin() + 2, rows.end(), Wide(0)
    );

    int olderTotal = 4048 + 1 + 1 + 10;

    int earlierTwoSide =
        5565 + 3060 + 816 + 153 + 2549 + 14 + 1;

    int earlierTotal =
        23366 + 8583 + earlierTwoSide;

    numbers << "printed_rows_sum=" << rowTotal
            << " printed_steps_sum=" << stepTotal
            << " two_side_rows_sum=" << twoSideRows
            << " older_formula_sum=" << olderTotal
            << " first_computation_rows_sum=" << earlierTotal
            << ". ";

    if (rowTotal == 49626ULL &&
        stepTotal == 47531475220ULL &&
        twoSideRows == 10553ULL &&
        olderTotal == 4060 &&
        earlierTotal == 44107) {
        checked.push_back(
            "Verified the arithmetic of the printed row and "
            "step totals and of the earlier computation's "
            "row count"
        );
    } else {
        discrepancies.push_back(
            "At least one reported row or step total differs "
            "from the sum of its printed parts"
        );
    }

    // Preserve the supplied digest literally.
    // No missing characters are guessed or restored.

    const std::string suppliedDigest =
        "765ade6d386b256e906109b6991ed72117f49225aa2feea"
        "113723194702accfa";

    bool digestOK = validDigest(suppliedDigest);

    numbers << "two_17_15_5_4_digest_syntax="
            << digestOK << ". ";

    if (!digestOK) {
        discrepancies.push_back(
            "The supplied two-17-15-5-4 digest contains "
            "113723194702 and is not a 64-character hexadecimal "
            "digest"
        );
    }

    // ------------------------------------------------------------
    // Final result.
    //
    // The primary negative controls use exactly the original
    // procedures with a sign corrupted, one required type deleted,
    // and the frame size shifted. A fourth control removes the
    // missing-name hypotheses from an H3 exclusion.
    //
    // A failed auxiliary identity is reported separately. It is
    // not automatically a 56-point geometric counterexample.
    // ------------------------------------------------------------

    bool signControl =
        example.original && example.rejected;

    bool allControls =
        signControl &&
        coverControl &&
        geometricControl &&
        hookControl;

    numbers << "sign_control_rejected=" << signControl
            << " type_deletion_control_rejected=" << coverControl
            << " shifted_geometric_control_rejected="
            << geometricControl
            << " weakened_exclusion_control_rejected="
            << hookControl
            << " all_controls_rejected=" << allControls
            << " elapsed_seconds="
            << std::fixed << std::setprecision(3)
            << elapsedSeconds();

    unchecked.push_back(
        "The unrestricted geometric assertion for all "
        "56-point configurations and the general transfer "
        "from the earlier paper"
    );

    unchecked.push_back(
        "The unrestricted nonexistence of 41-point signed "
        "orders without six-cups, the complete B4 and B5 "
        "exclusions, the unresolved display positions and "
        "the nonexistence of all five two-sided types"
    );

    unchecked.push_back(
        "No author CNF files, unit-clause ledgers or SAT "
        "refutation certificates were supplied or replayed. "
        "Counting cases does not establish their coverage "
        "by refuted formulas"
    );

    if (!discrepancies.empty()) {
        unchecked.push_back(
            "Input or auxiliary discrepancies. " +
            join(discrepancies)
        );
    }

    if (!allControls) {
        unchecked.push_back(
            "At least one negative control failed to establish "
            "its required rejection"
        );
    }

    // All claims established by this program concern restricted
    // families or intermediate finite assertions. It cannot infer
    // HOLDS for the unrestricted theorem from those checks.
    //
    // The only output line is the required JSON object.

    std::cout
        << "{"
        << "\"result\":\"PART\","
        << "\"checked\":"
        << jsonString(join(checked)) << ","
        << "\"not_checked\":"
        << jsonString(join(unchecked)) << ","
        << "\"control\":"
        << jsonString(allControls ? "REJECTED" : "ACCEPTED")
        << ","
        << "\"numbers\":"
        << jsonString(numbers.str())
        << "}\n";

    return 0;
}
