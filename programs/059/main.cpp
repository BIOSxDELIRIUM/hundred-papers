// Independent C++20 verification of all finite computational claims in:
// "Four Integers Suffice for an Infinite Additive-Square-Free Word"
// by Chunqing Liu and Chuyu Liu.
// Compile: g++ -std=c++20 -O2 -Wall -Wextra verify_paper.cpp -o verify_paper

#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

using i64 = int64_t;
using u64 = uint64_t;
using i128 = __int128_t;
using u128 = __uint128_t;
using Vec4 = std::array<i64, 4>;
using Vec3 = std::array<i64, 3>;
using RoleBits = std::array<u64, 343>; // 343 * 64 = 21952 = 28^3 bits

// ============================================================================
// Raw data copied verbatim from Appendix D of the paper
// ============================================================================

static const std::array<int, 15> ALPH_A = {
    0, 1, 2, 5, 8, 11, 14, 15, 16, 17, 20, 23, 26, 29, 30
};

static const std::array<int, 69> G_ARR = {
      0,   0,  11,  11,  12,  12,  20,  20,  21,  21,  26,  26,  27,  27,  29,  29,  30,  30,
     38,  38,  39,  39,  41,  41,  42,  42,  53,  53,  54,  54,  62,  62,  63,  63,  77,  77,
     78,  78,  89,  89,  90,  90, 104, 104, 105, 105, 107, 107, 108, 108, 122, 122, 123, 123,
    128, 128, 129, 129, 131, 131, 132, 132, 143, 143, 144, 144, 149, 149, 150
};

static const std::array<int, 69> T_ARR = {
      0,   2,   2,   4,   5,   7,   8,  10,  11,  13,  14,  16,  17,  19,  20,  22,  23,  25,
     26,  28,  29,  31,  32,  34,  35,  37,  38,  40,  41,  43,  44,  46,  47,  49,  50,  52,
     53,  55,  56,  58,  59,  61,  62,  64,  65,  67,  68,  70,  71,  73,  74,  76,  77,  79,
     80,  82,  83,  85,  86,  88,  89,  90,  90,  90,  90,  90,  90,  90,  90
};

static const std::array<int, 70> W_ARR = {
      0,   1,   2,   4,  13,  14,  16,  27,  29,  42,  44,  55,  57,  68,  70,  82,  96,  98,
    108, 110, 121, 123, 137, 139, 151, 153, 164, 166, 181, 193, 195, 196, 210, 211, 213, 214,
    222, 224, 225, 235, 236, 238, 250, 252, 261, 263, 265, 277, 279, 290, 292, 301, 302, 304,
    314, 316, 326, 328, 339, 341, 352, 354, 364, 366, 376, 378, 389, 391, 392, 393
};

static const std::string SEED_STR = "dcaceacbdcbcacebfadcbceacafadceadcacbcacebfa";

static const std::array<std::string, 6> TILE_IMAGES = {
    // a
    "313300201300100201223220331220131200322022101121133213022113032200132011220120"
    "011203001332110020032022100230022322022132330112003",
    // b
    "201213001033200331330211332303321131101131121323301122330021132133013231122322"
    "033112032021023300230011330013233033233132022113032",
    // c
    "022330332300133221223220030010302301210020331322110033133031203313012113112233"
    "033231202132100230132330200332330331233001002301332",
    // d
    "130332330022103220221133233002032201002003010023301122302003323303313032212233"
    "132203002322022330332302003323303313323300221310032",
    // e
    "021101300100200112230231011220102322122013303120332331102310223002031120100203"
    "001131121103110021031123220331232212200121011332212",
    // f
    "132200323301303320030122022320123200100310123002001003320322003002001220223221"
    "220010212300201022120100211332022122032200323303312"
};

static const std::string J_BASE = "022110131101211013110033230";
static const std::string J_P1   = "2211013110121101311003020332211013110121301003132311";
static const std::string J_P2   = "033201312110210031";
static const std::string J_P3   = "00332101322100";
static const std::string K_BASE =
    "012023212320323130313212023130131213101201031321202132302321202123121012131032"
    "312102123020103101210131231303132120";
static const std::string K_P3   = "2010203013120231210121310313212023213230323130131202";

static const std::array<int, 31> K_STAGE = {
     4, 12, 13, 15, 13, 13, 14, 14, 12, 13, 16, 14, 13, 15, 14, 18, 11, 14,
    14, 13, 14, 13, 12, 12, 12, 13, 13, 12, 12, 13,  3
};

static const std::array<int, 31> Q_STAGE = {
     0,  2,  2,  4,  3,  3,  4,  4,  2,  3,  4,  3,  3,  4,  4,  5,  2,  4,
     4,  3,  4,  3,  3,  3,  3,  4,  4,  3,  3,  4,  0
};

static const std::array<int, 14> O_OFF = {
    46, 90, 126, 365, 343, 365, 243, 86, 365, 365, 236, 236, 134, 46
};

static const std::string SLOT_DIGITS_RAW = R"(
000 EFG3IJHTKLFH IJG8NOKNPHTK FOKEFG3IJMNO KNPMNOKFQKNP HTKFOKLFHIJM NOKNPHIJG8NO
072 KLFHIJHTKLFH IJMNOKNPHIJM NOKLFHIJMNOK R9PHTKFOKLFH IJMNOKNPMNOK FOKNPG3IJMNO
144 KLFHTKFQKR9P HTKFOKLFG3IJ HTKLFHIJMNOK NPHIJMNOKLFH IJMNOKNPMNOK FOKNPHTKFQKL
216 FHIJMNOKR9PH TKFOKLFG3TKF OKNPHTKFOKEF G3IJHTKLFG3I JG8NOKNPMNOK FQKR9PHTKFOK
288 LFG3IJHTKLFH IJG8NOKNPHTK FOKLFHIJMNOK NPG3IJMNOKLF HIJG8NOKNPHT KFOKEFG3IJMN
360 OKNPG8NOKFOK NPHIJMNOKLFH TKFOKR9PG3
)";

struct RawVariant { int type; int len; std::string data; };
static const std::array<RawVariant, 14> VARIANTS_RAW = {{
    { 0, 212, "yMmhKJlDNmWVXhayAhrhDlFV3QDRxphGC8KlF23cYk9yMmY+y+DB1VhCuAwpx8y+yz+Wq13+Kw3MRF"
              "jNwAV93c+ehrhDlFV3IjJxphOiYMlFeZ68CX+Kw8y+yDhfVhCuAwpx8y+yzyYsX3" },
    { 1, 257, "u3EKFq+y+jerieFlZzGmWicBJ68V3b+zUut6r5y+S2DXkDleFlV+O2JFOH312bkSKAfh9qpfFV9dmW"
              "S91oGTH9ohiMlsy+yD2rE2lFhzGw8C4ZRaYV3b+zUmtarb+yUej9CjFeFlVyQARFIPZfe5CUMWfhXs"
              "x1lV97wWSX1oGTH9" },
    { 2, 189, "uDlF8vWGz+WEQWm4oR1ZmxptEc+DuA32lFBwpxtx3I7CjepRpBCfehvA1dnWGmBoDlFenAQz+WEQWm"
              "4oR13wpxtEc+DuA32lFBwpxtphOdkD8xJxZk12BnYfdnAQwZ" },
    { 3, 223, "WamWiFVAP3nByzOzElr5rbjFb+WrsJxbkoNoe1lmGzGxpxtAKpsy+W4herx3oA12JWFbCeFlVx0W6w"
              "AiFVAP3nByzOzElr5rbjFb+WrsJxbkoNoWfFwQzQpxptWKps+yAaherphuA12J8l5ieFlVx0" },
    { 4, 245, "IR8Jphmxp7lamqBaj6lmtZrxyMNKNsyMmhKJlDNmWVXh4y23r3jFlVhGDRpx3IiYMlF8h48C1+KoAy"
              "+yj3IR8JxZmxp7lcos36jcFwtBrp+KNMNqyMmhKJlDNmWVX3c+ehrhDlFVZGjJxphGkYMFlYh48C1+"
              "KwAy+yj3" },
    { 5, 107, "W4uWElVSl2D4213+1sXE8a5rJZMpAsIfaG93AaoAiFVUFeD4efB+fq9iY6brRZKpAqO1cIfB" },
    { 6, 104, "yI2JFOH312bEUKA1BXsp1lV17w8S91oGTH9yQARlGPhfe5iSMWfZ9qpfFVXdmYU91oGTH9" },
    { 7, 309, "eXFuGzGxpxtYMpsy+Wa32rphuWfeRAl5EeFlVxGmtA3kY+yE2lFVlFeTm8y+iq313oGCkHA+jMmtx1"
              "VJMNwpx9scmq+8y+yv39Cz2Phe9loQzQpxptWMps+yA432rphmWfeRYFbkeFlVxGmtWhC8y+ieFlVF"
              "lYTmY+yEshfhuGCkHA+jMmtx1VJMNwpxfq6uq+W+y+v39Cz2Ph" },
    { 8, 197, "W4wAElVAP3nByzOzElr5rbDl5yYrqRp5CuNuA1lmGzGxpxtAKpsy+W4herx3oA12J0Y6wAElVWHhvZ"
              "+zIziFrbr5Dl5yArqRp5CuNuWfFwQzQpxptWKxq+yA6herx3we12J8" },
    { 9, 208, "WcmWiFVUFej621ByXs9iY6brRBKpAqG94Q1hzKAw84oAC8qyM8tYElDlmaYkch4S632fF2YcoAiFVU"
              "Fejcefhyfq9iY6brRZMpAsG94QXhzKAw84oAC8qyM8tYElDlmaYkch4S632fF2" },
    {10, 234, "84wAElV2bDcYMmuP16C4QF7y+bU83w56ehr5bNAnbZ+nGW6PzGSF2D4eXZ+1sXE8a5rJBKxWsQXcGf"
              "A4wAElV2bDcYMmuP16C4Ql7y+bUAhmb483r5bNAnbZ+nOAaHzQUlejcYfhyXqfC8a5rRBKxWsQXcGf" },
    {11, 234, "WamWiFVY5D48KwoHf4k6QF7y+bUeBwb4e3r5bNAnbZ+nGW6PzGSF2D4e9Z+Xq9E8a5rJhKpAsQXcG9"
              "8amWiFVY5D48KwoHfakcGld+y5UYhmba23r5bNAnbZ+nIAaHzQUlejcYfhyXqXE8a5rRBKxWsQXcGf" },
    {12, 229, "ElDlmaYEcB4Sa321lCehe1231QIiY94cIz8auAiFVY5j48KwoHfakcGFd+y5S8hm5683rb5NWnbZ2E"
              "lDlmaYEcB4Sa321lCehe1231QIiY94cIzY6wAElV2bjcYMmoP1cCcIFdy+5UehubaYhrb5NWnbZ2" },
    {13, 155, "yMmBMJlDNmWVX36+W3r3jFlVhGjJpx3QkYMlF8h48C1+KoW+y+j3+Kw3MRFjNwAV9Ba+ehrhDlFVZG"
              "DRxphGkYMFlYh48CXyMmY+y+j3" }
}};

static const std::string REPLACEMENTS_RAW = R"(
01.010 G40Ia4  01.012 G808i2  01.105 S-0Rdh  01.109 S-0wdv  02.016 W80a98
02.025 090IW6  02.055 St1jkh  02.111 qV1dkk  03.028 ee0I16  03.031 ee0YW6
03.041 Gq0WX6  03.056 yN7vNy  03.060 yU7Zwz  03.072 Sl7ZUz  05.014 380WY9
05.110 lr1fwl  06.005 8Q0GO5  06.099 pl3Jth  07.006 4n0KX4  07.030 aI0KK4
07.060 +v3+Ds  07.100 vV3hjk  09.002 8C0i28  09.098 B-1-go  10.011 GX14e3
10.036 i808XA  10.067 lmFfw+  10.107 ZTFthg  11.009 0D0Oe1  11.013 0L0Gu8
11.024 Wa0aX2  11.108 ph3T+i  11.112 Zz3pFp  11.124 pR3c-o  12.064 0B0GO9
12.097 xw1g+v  12.113 xw1Z-g  13.000 8o0GeA  13.004 0j00g5  13.098 ph7sLx
13.102 xg7cRz  17.038 KO0YG3  17.074 xr3rJx  18.039 CI0295  18.051 Gm12Z4
18.071 -U2-Ay  19.044 CG0g21  19.048 S00WF0  19.060 CG0i82  19.075 tp1fs+
19.077 Nx1fwt  19.085 tT1wvw  20.006 S20aP0  20.046 iG0aD0  20.077 N-2dsp
20.096 Nl3jgz  21.007 4C0aC2  21.095 +U1Z+j  22.064 450iW2  22.087 -w0vds
23.002 C402u4  23.042 C400U1  23.075 -w0wFp  23.091 -v0NUp  24.003 070We6
24.089 p-0V3z  25.052 h00iA0  25.077 xt1f-g  26.066 Wo00w1  26.086 h-1f+w
27.015 4O0CG5  27.095 R-0Jxr  28.056 450AH1  28.079 -w0wNp  29.054 4E0YW3
29.058 2E00J6  29.062 690aG6  29.081 zz1pJl  29.083 xz1DFz  29.085 T-1J-g
)";

static const std::string STAGES_RAW = R"(
01.000 G804e6 G40Y1A a00YS0 4804aA 090A64 480YA4 a000QA G402YA 0A0CP0 480i44 m00qG8
01.011 480OW9 m000D3 4204YA m00WO6 480aQ0 090GL4 480AW6 G10Wg1 440YL0 060iW4 K004eA
01.022 060uG8 440u28 G40IW6 480CW6 090C46 480u28 060gW4 440gA0 060YM0 480KM0 G20C86
01.033 0608eA z00fU1 c30r56 i30+n0 o50fv4 l00+D0 n30l34 x00Qj4 t00VB0 q60Uf4 Z50cd1
01.044 R10UK6 Z50TL4 c90fb6 T10z46 Z50F36 q90tH1 N20ZEA Z-0tBj pz0fQ- dl0+H+ +h0Z+k
01.055 Vh0+3l -g0rhy ty0N6- q-0Z+h Vy0RL+ dl0Qtv ts0Vpu -i0cwt tj0+Dk -o0-Ay J-0pNv
01.066 tw0ZNx q-0Dw+ vt0dkh Z-0xMy Vk0Dst q-0V8- -u0g+h sl0slu zh0gk+ dl0Edz yx0-og
01.077 yx0jD+ q-0fvl Vw0wzo rl0Ef- +y0tBy P-0M+h Vy07Rx kl0jNw L-0b7- +v0vFk dz0FO-
01.088 -g0szg ly0xuy +h0+ml 7-0dRr -q0vo+ yx0-Op Nt0g+v -u0swv -g0jNv Vh0Fu+ xj0bht
01.099 hl0rps -q0PQ- -o0-uo g-0+Js kz0-oq -i0Mzr yx0+pq Fx0g-i 7-0ctp sx0huz pt0xgj
01.110 tp0Qvl q-0Uxu -q0b+h yt0Nvk
02.000 e00Aa1 0A0OW6 W400c9 180WA3 G802K6 W10A19 440Cm8 0O02L2 e008L8 K0043A 880WA9
02.011 C00oG8 K00CA8 e000U2 G20q28 G800gA W10Ym4 0I00QA 420g0A 0902g1 O00e29 840AY8
02.022 0604v0 0C02n2 8G0Y19 e00Wa6 W10WL8 110qA0 W804e6 G20Y4A C00g48 820a13 0Y0mP0
02.033 820g88 090YB0 1W0m38 810CG5 G802O3 600CWA a00A49 8202M8 060WOA 0O0A15 4404Y5
02.044 840g0A 0a0C26 8802O5 4G0g28 e00Ae1 090GY6 050o28 QI0tH1 B90-O0 fY0vf8 cC0F66
02.055 xo1Voy -C1bVp -A1cwl Rr1hFy VB1lBw -A1xhg C-1gg- qt1dli xB1dTw -m1Vvg m-1cB-
02.066 xn1Pzh Rp1p7x -61+Zp q+1BQ- it1Mg- hs1Df- -C1B-o K-1wn+ Rr1wTw pF1tgw z71-Ah
02.077 5-1BP- o+1hkk -C1xKl -I1-uq qz1gQ- hN1g+h it1dFy -C1lso yv1Zv+ Ry1NO- xo1B+v
02.088 -A1lvu qV1gP- xn1lEy xZ1VAz Mt1c+p yd1fvx xn1hyw St1dTy -X1-gq e-1fb- O-1J+w
02.099 qt17+y -a1+hg S+1czj +L1tro pF17ly Nh1+hg i+1gg- +Z1gwl xE1VHz Vq1+po a-1fvt
02.110 ql1Zg- q+1dFs -31zro hr1fvl Zx1lbw St1jPt -K1gsl -m1PVh
03.000 CK0A91 mH0q28 G62uW4 WY2AB0 Wm2YQ0 CY08K6 CA0OK1 C122M2 0O30g6 0C3gG1 2e24e6
03.011 G912a6 S402Q4 aW1YK1 0D20gA i80GY6 2a12O6 S400g3 8q0I58 8G32e6 690YB0 4e1A26
03.022 0v0IW6 0o2gm0 4K1i0A iW0e46 C03A46 O42CL0 eX0I86 0n1oK0 4912N0 eX0Y46 i10oY0
03.033 SW0gO0 0C30g6 0I32O6 QW0eC4 4n0Ga9 G702eA i20I16 0D10s2 mm0We6 CC0I89 W612a3
03.044 e22mH4 S40AJ0 SW0Ya1 Ca0AW6 0A30c5 i20A31 0J1Cc0 Wg02i2 y00AA1 4Y1CY8 0m3u44
03.055 t77FRp yU7vUy xR6Vrg jV5rvp sd7fwt yN7ZUz -H7+Jw +J7sO- -67V3z i+7BVy Zx7+Mr
03.066 Vi7P+j lJ7-qq Rr7hfz it7gdl Nz5vI- l77wlu yh7ZNz 7x7zhi tL7Fix qV7fwt i-6ptg
03.077 Rl6ctp yj7dyp m-7gtj iz7JQ- q+7pdh VV4-2t l77vlu 3-7xjg pU7Rit B+7Ne- tT6VBh
03.088 RT7jry vl5lik yp7bvl lB7-Ap yh7xKz -57la+ cV7zW- -67-Kj Sz7Jw+ pz5fdt wy7kxo
03.099 kl6E-q Jx7gwz VF5Qd+ Fw7wRp -c5-gq zD7+vg pT7f-g RF7rUh -37xBk Sz7Qf- nz7d7z
03.110 Q+7dkh xv6vlu SV7wwy Vj6Qdt -u5kix VD7xLr iz7Bf- Z-6Z+y
04.000 450272 0L0CWA K80gA0 4m0872 0L0AWA f00gA0 K10gG2 0c0CWA K10u48 460uG2 m40CA1
04.011 WK0A8A 4A0g05 a40293 0D0AG6 q00gA0 4O0o84 m40Og0 WK0CWA 4C0g06 q00253 0M0A8A
04.022 4C0g06 4608D2 We0A8A 4C0gY0 450u22 0b0AGA K20qY0 4608f2 mG0A8A q008f2 q00iI0
04.033 0L0CW9 f000cA q008T0 CW0gG8 GC0A4A 4H0iW4 K40oW1 GA0C46 WA0o88 a10uC0 WI0C8A
04.044 K808P4 4504f2 G50Cu0 WO0A8A K80g24 a40q42 G60Ae8 a80o28 K20i41 0L0AWA q002D1
04.055 -b1lhg -n1+Bv xr1UFw +v1g+p -b1wUh -q1tDv xp1Fpw n-1Mc- -J1hxo -S1lBj xs1Vuv
04.066 E-1gk+ -Q1zyg -q1+By xF1Tdv q-1fg- VN1zfp Vs1zvg xR1RFv ht1Zw+ -g1Q-u -i1tBw
04.077 ht1Zsx n-1Bw+ -c1zBh Vj1tpg ls17xw S-1gZ- -M1xho -u1tBh yt1FZx kz1Rlg td1pQ+
04.088 -Q1zBs Nt17lw q-1bg- -M1+vo -n1+Bp dt1Fkw q-1cg- lN1xvo -q1zBy st1BVw kt1cE-
04.099 -L1zrg Vd1+Zh pt1cvx E-1gkz tU1+Zp -u1tBy xj1Tvp +j1klq b-1Qwt Vr1lJh kt1J-u
04.110 +d1vxi VN1+ko -S1+Pv +s1rpv xF1bwz -b1+vg -q1xBj -u1Pkz
05.000 0L00gA e40GOA W30m31 0g0Ib0 320YX4 0P00b9 O10Ym4 O10AX2 C10oW1 We02q2 340AWA
05.011 L004e9 0702e3 0Q0A38 8Y0Wc4 WC0Ai0 0B0AWA f00gm0 e80433 070YY8 0E0W55 8C0m38
05.022 0q00M3 0n0e68 3102u8 W508Z4 GC02e9 e200gA WO0IO2 0i0AWA e10g28 e408y0 0B0A38
05.033 eW00h1 0c02e9 0u0YZ0 3402e3 e802Z4 GI0GL8 0i0g28 320AWA 0E0g06 GX0YWA O10o22
05.044 0700f6 W30YJ0 J00gA0 8m02g8 G60um0 0B02YA 830a15 S00WT0 0L0gA0 8C0Ke8 4K00DA
05.055 3d0gc5 ep0gZA my0EU4 p+1h7z st1Jxw +d1Vhg B-1Dg- lp1pZl lp1tO+ xs1Q+k xr1Zlv
05.066 pz1pwy -b1Z-q xs1Zzp xd1vbl pl1Uvw -D1-ar xr1Fdh Ut1Qly J-1Ttg ls1Pxw hx1fU+
05.077 xs1Bwx pt1gf- lr1Qc- h+1wxq xp1doz Z-1xez -o1vxo xk1-Ah k+1c-o J-1xJy -o1xhu
05.088 hV1vxo jt1+6t lp1g-u -q1lkg Rl1gwx xs1-Ay J-1gFz lp1gg- xp1-go xF1b-u pt1lJy
05.099 -n1lDw h+1Zkx xw1g-g Z-1dUv Fz1lBp xs1gtp B-1-iu px1Rlg Vp1ck+ xp1fdl xw1lZv
05.110 st1g+k S-1-gi Rx1vZz xr1juz pt1lBj Q-1Zxp xp1vwp +T1ZVy J-1Zxy b-1gxp
06.000 J20m23 5C0WK6 8e1WH6 D400Q3 4a1263 0i1GH5 960g09 OC00v8 Z202eA 8Q0Wu4 1X1A38
06.011 WC1GB4 Q802D8 WJ0W71 p00Yu0 8X1Ki0 8J02e6 S200gA 2Y10BA 2e1A8A m90m38 8D0gA0
06.022 Q10KA8 0i1GO6 CW1Yg0 W51C68 eW10E5 C50gm0 3W12u8 OW1mB0 0w00gA HW1K8A 6I0WE4
06.033 WS08H5 8X1mX4 ZG0m34 B40OWA EW0q81 f80WX9 WS0WL4 S102eA 0P1iW2 0T0Wg4 v00iY0
06.044 OC0Gu1 e11CI1 WY1W65 B10gY0 J108KA 5e02eA OO0G6A 8a10gA WB0Wh0 eI00M3 J10gC0
06.055 B01aY1 GZ0Wk0 0T0OI2 Vr3jlo Rt3b+h -b3cvt zF3vFv -b3hlq J-3Zwz VN3Qrt +d3cJ-
06.066 Z-3fzp pt3Jf- -b3Qhl E-3Rbl rx3+ku xp37Q- zk3QVv dz3Bdl -i3lwg R-2Mtr J-3Twj
06.077 -q3-Av ld3zjg h+3RE+ hl3sRs rl3Es+ vl3hhr Z-3Zpz B-3syj kV3dli Vd3jzo p+3ZUz
06.088 lk3xho jl3Qrl -b3lhu J-3sBz Fz3vol Uz3kgt -i3lBp J-3Zwz VN3f+p vx3pJ+ v+3bwt
06.099 xk3J+p Rl3D-i R-2Mty -b3xyg hl3Jb- B-3-Op xh3-2x Rl3cw+ J-3Jwx tj3zpo +h3luh
06.110 J-3Jwx Rz3fzy g-3lbk Ul3Ryy ld3vlq ht3ZE- hx3cB- D-3lDk lh3xyu R+3pys
07.000 KW14L4 We1qe0 4J0863 HG1274 1u0CE0 iG0G65 0S1K34 CH08b1 2q0GXA 0o10g5 0U0a54
07.011 WM0W56 2m1iI0 F00I34 I81Ke4 4e1CQ0 q10KC4 0q1aC4 eW1856 8S0AB0 BW00B6 891WM4
07.022 4i0CD0 710i24 8f0OC8 GC1AJ0 S10CC4 i20Ce4 0u1Ci0 c10YO4 0n1GL4 S10AJ0 B014C9
07.033 C904K5 4O1iC0 GJ0KG5 MG0Cm4 GS04g1 Gu0iC0 S20KW6 C308S4 BW0iY0 0f1eG5 u10O34
07.044 4e1Wg1 0n1YD0 WP04e5 3G1O54 SG08P4 Ca0aZ0 S10A34 SG04P4 8m1Cc0 1m1K86 0c14M4
07.055 G70Wc1 1m1An0 d004L4 -J3dbz P-3Ru+ -Z3-Cs VV2-Aw -D3+3+ c-3fh+ -b3sRy hx3gwl
07.066 -n3gd+ 7-3gf- Tz3xJs pz3jux Vy3R7+ M-37g- wV3tpu vl3btk lV2Q-i q-3Jb- Ux3xJk
07.077 yV3cjt Vy3lY+ Z-3FFr yt3vpv -v2Tdk Vy3+ho S-3pO- y+3-Ow wl3f+k xk3tru ls3dX-
07.088 -u3lZk -f3P+h L-3gF+ yt37D- xy3TFk yV3rgl i-3zho S-37g- xx2+Jk -y2VZk B-3gc-
07.099 +h3gQ- tj3hlq S-3+hg J-3Vhu dz3rH- +r3wFw -n3Fql Vw37d+ u-3cc- Nz3FRs Fx3Dvx
07.110 Q-3w+i P-3Jc- J-3cVh Rx3gsl B-3kit xd3wK- dz3tiw sl3c+s lR3bZ- L-3fc-
08.000 C00iC0 W40Y46 O004u1 X00g22 0502X6 I00AO8 X00i82 410i0A 0O0YW6 A00W3A 440g05
08.011 240gW1 0500w4 A00239 110iA0 W40YW5 280a13 180CY2 H00g28 840ae4 A00A38 A00gI0
08.022 140i05 K008v0 600i24 220Go1 W10Wg4 W40m16 050eW6 K00i48 210gG1 240e1A O00i0A
08.033 C00I32 0O0OW6 0302IA 440gW8 A000B6 W40qY0 030YK8 C00IA1 W404Y6 0O0K2A e00AG3
08.044 210i09 440Wn4 0604H3 600AZ0 0O0W93 0500E6 2200bA 410q84 060q24 0C0aX8 C00iK0
08.055 210g06 O00uA0 0O0CW3 iO0Mg9 YE0fc6 iO0gQ6 ly0zAz wx0c+h q-0bc- hz0Vqv px0hix
08.066 +r0zJw n-0cc- zr0P-u lw0Ekx -u0g+h n-0fg- M-0VEy yx0dkv Ux0cvz n-0gZ- Rx07dz
08.077 pz0kRv Vv0+Zv P-0cb- ty0gwx xv0Fww -o0jFp q-0fg- wz0Fuz Rz07Fz xv0fVh Fx0xuy
08.088 Fz07dx Vy0Jc- +r0blv b-0Qwx xj0Q-g Vv0lG- -u0wlo B-0ZP- Uz0lMp pz0FMz Vv0tZh
08.099 p+0cg- xv07lk -o0w+g -u0vlo D-0bg- s+0twg px0jqx zv07j+ -o0zho yz0zBv ly0Fhv
08.110 zv0T7z f-0gc- px0+I+ px0-Wl o-0fht h+0vu+ p+0wnz dl0Zwl zw0kdh q-0wK- lv0jB+
08.121 c-0wfz tv0hB+
09.000 0c0g21 i00Co0 e80455 i00mQ0 4C0K64 700WH6 0u0Wa5 0u0Wc1 0u0o03 0E04c2 0B0KWA
09.011 c00qK0 J00K91 2C0CWA 8A0mH1 1Y02e5 Z00A43 490A8A 8C0a15 S00gY0 O80YH8 CG0g41
09.022 6G0WH5 a20m38 i00iI0 0E00w4 B00Yf0 160KW9 GH0WeA 8900Z6 WA0AY4 4e0gI0 G60WX6
09.033 K200gA q00a2A B00436 S00gO0 4C0Gg8 Y20CH4 Y10iG2 G304XA a80YWA GA0KW6 5G0mO8
09.044 430WZ4 e80874 Y80gI0 8I0Cm1 0B0mO1 4A0496 C20q24 i00C25 620i28 0D00P6 WC00g5
09.055 0J0qI0 0B0GA6 620mWA X80i21 C20C2A 1A0We6 lr1pFw B-1N7t -B1+po xr1vzu zF1vto
09.066 xs1rFy VR1Jv+ tp1tjg u-1fg- px1Uhh B-1Mvz xr1Bxp -B1gg- ht1vli yx1stu Nz1Vez
09.077 +p1pUv xv1srh J-1siz th1dul i-1g+h pt1bxp -E1du+ yx1TO- -J1+Bh g-1Ew+ -J1P-u
09.088 Fl1Nzu lN1wlg B-17B- tU1Vny Z-1dyv dx1b+v px1Lg- Nz1-W+ sx1Qvx xw1f+h hx1Nzo
09.099 tp1fxv ht1-oo Nt1Flo Rx1-Oy hx1Z+s pt1-0- pz1j+g Z-1gU+ tN1fVv 7-1xny -B1vFh
09.110 vx1Zvz B-1Nzo n-1zju VF1why VF1x3+ S-1bc- b-1cxh M-1P+h -B1lA+ Vj1kZ+ -i1Qlk
09.121 S-1Z-i M-1Qg-
10.000 g018e3 KI0gG4 0S1iI0 WI1C34 O41Cm4 K30CI2 KI0K32 3G1m32 3X0GeA qG0gG2 7804u8
10.011 831CJ0 KW2m2A I11i0A b10We6 S802T0 4O1C2A 2G6CI8 GH1iI0 W51OZ0 J80A8A Z40qe0
10.022 0740gA eW1OD0 KW4i84 0E1WeA 4O1i28 8e1im0 C054eA 0S22eA S40e34 aG1eY8 N00g28
10.033 WY1IGA 503q0A 0Q2WeA i0425A q04A4A 870qA0 0K50gA DG0OA2 v00ie0 e90iC0 M20iA0
10.044 aW4C29 170q21 4C1AK4 KH0ei0 0I6o82 4e1oA0 4O12A6 WO1m2A a41qW8 0o1We6 8S0K32
10.055 XW1o06 0q10g6 WO1AB0 8J0Cn0 QG0g0A B10q28 rLFptg +mFFJ+ LFFf-g 3zFUrs i-Cgg-
10.066 p-8rto luEfT+ xU9-Yw -qCNNp zBERFv RuFjC- h-8f-u kTEvlq 3+Fplo ldAEVj nyFflp
10.077 9tFFf+ tnBUa- PjFlSh SzE-go xv9ghz tpCsfl NsBPzw rzAEth rVCxko VBDxjg ckFN+g
10.088 qwFgg- 7-CvI- xU9+op -9E7Tx ikFfg- -d8s7x ENFklu -1F-Iw hlC-gg VLDczh xpApf+
10.099 BVE+pu -T8FLx FyBRnl tRAvlg xfERkw yl9v+o ryDwlu 7VEslg ZvFdkp -T8dUw VR9gvt
10.110 xpAwlg lCFpit -g9flp dyEwtu nVExkg RLFvSx dFEdEx hx9wtg +9FVez ziBlJy byF-gg
10.121 hdEstg tjCFli
11.000 6G04e3 8C0Wr0 O20OC8 KG0AW6 0L0qC0 0D0Gb4 WI00B5 C01i24 0C1i09 8K0KX1 OG0g24
11.011 CG0i44 4W1Ae4 830Aa8 4I0Ai0 e20Af0 Z00m46 GC0mY1 I01KWA OG0g88 4C0I15 e1045A
11.022 mG0GaA C40e38 O20Ye8 W90Km4 0q04K5 0m1iW8 m10im0 e80AW9 GX0YB0 WK08b4 WX0IW9
11.033 OW0o48 8K0eJ0 WI0WX5 KG0A38 WK0Om2 8H0C58 KG0o0A m10G36 0L0mY8 WI0CW5 IW0AW9
11.044 4C0IW3 8H0CZ0 C40gI0 K20C2A GW1u06 W11CW6 AW0Ym1 K10gC0 8K0WU0 WI0Ai0 C01A38
11.055 0D0e64 WI0Km1 KG00g6 e20A1A I20IX4 WH0CG3 Wl0bfA Gx0vu8 um1dL1 3g1pu1 ph3TUv
11.066 Zt3bzp +73scz Fy3wFk K-3rFj Sl3f+h hp3Uhp xf3Jkt tb3bwz ZV3E+r ZV3TSx -L2VEp
11.077 xQ3Zf- uV3g+p Zl3cg- O-3Uhp -L2zhu n-2zgv sl2fh+ xo3Fxg xN2+hg 3-3Vex +q3N7z
11.088 ph3kbx -L2zju i-2Dzh it3+wi Sz3Vmz -A3zBv iV3b-i Zt3g+v uz3UUy -J2+hg yk3Ety
11.099 gl3J-i hN37d+ -n2fvl qV3P+s xB3rwh py3VBy -L2vFp qt3PF+ ul3ZUz xg3vtq u+3fvx
11.110 ot3swh xE3fc- ph3xDy yy3cg- yr3ZVy uz3Fzq xg3cv+ K-3bvl ql3fxk Rz2FTy Rd3sli
11.121 x73cv+ u-2f+p uV3czh Zz3sds
12.000 4C0g28 4A0CA1 J00C4A 640AX8 K10YX4 680q09 WC0Wo2 8C0AW9 m80om0 0E0iW8 e80Ae2
12.011 8m0WT0 C40u48 H80O8A B00o0A WA00gA B00Ym2 4C0u44 8C0oW8 8C0C26 450Ye8 2A0uO0
12.022 0b0Go2 C80u84 0u0079 0g0e64 B008e6 0n0Gi2 GC0m49 8900d2 0B0gW8 eG04e5 5G0g28
12.033 0D0IB0 OG0Y26 0E0o0A AG0Ge3 380i28 0D0G95 GC04e6 J00m92 4a0OWA J00a26 2I0Ka4
12.044 B000P5 Y80mW6 2m0u28 B00WeA q00me8 700ge0 0i02E2 380AZ0 4Y0i48 S00GYA 380eWA
12.055 J00We6 890mW9 7000gA X80K16 0S0OWA 680OA2 0o0K2A 3W0AW6 8A0AD0 8A0mG5 -q1gvt
12.066 J-1g+w xk1Ne- yt1gw+ xp1dQz -D1gg- v+1csx -D1wlg d+1Df- Vv1vlg hx1hhw i-1-gg
12.077 J-1wuz hx1g-g tv1RX- -u1fwl xv1Jw+ -n1d+g px1xki -B1tEr w+1Rlo Fx1Zxs +y1te+
12.088 b-1zat yx1Flu ht1fVk hx1xLr lp1+Bv B-1-Wx Z-1cwx +T1FZz q-1lZh px1flw -P1slg
12.099 tv1Ng+ -i1p+i px1f+y R+1vjp lv1dys ls1Bg- pz1Zjl -B1P-o -E1NTk S-1zjg u-1hO-
12.110 zr1Mty Fx1xIz Vp1pFj px1p+g xs1zup B-1gp+ ht1lZp yx1-ii Rz1f+p pt1hRs -M1Pg-
12.121 h+1Ukp xp1wFs tv1tZr VU1gVw
13.000 0p00cA ee0IW5 0C30c3 350CB0 8i0Ge5 8n00gA 0r02e6 r00g88 ae0C85 GB0We5 6m0AW6
13.011 S10g22 iW04J4 a900w1 0v00fA y00i28 8b0WX3 0A30g5 a50YE0 S20Ao0 Ca0e25 mX00gA
13.022 O032e6 0v0ga0 9e0C49 OY04A5 Wu00b6 h00C31 4Z0Gf4 SG0o0A 0M20JA i02C2A E01oA0
13.033 4u02aA K30gI0 mX0im0 O30Wo4 am0CWA i10g28 ee0m15 0632eA 8e2gA0 Go0i05 O60WQ2
13.044 S40CGA E10C38 eX0g28 063WOA 883g09 aX0A83 L01OK8 W83Wa6 y00iA0 Ce08X3 a224O9
13.055 W700f6 S20iA0 em0WH6 OK04e5 Gf0WY5 iW0q24 uW0m38 C60GY9 Wg00g3 J10iY0 fz7fR+
13.066 Jl7bwl yR7lcw tx4kxo tR6Flq E+7Zjz lx4rhh t77jzo y-4Zc- Bl7vEz hN7pjh Vt4gtp
13.077 yv7vq+ Jl7cwx -s4+Bj yw7glp hk7Fgl -c5Rkj -y4+wg VF5-uu dy7wyh qx7RMt -F4klu
13.088 Zt7P-i ux7Ppz pd7Ne- -F4zhu Dz77tp Rv7-io pk7bP- -F4+wu kw7Pjl xB7Zxy xg7bRl
13.099 yT7+ku Bz7c-g sF7c+s ph7sPz J-5zBk q+7slg xL7-Aw yp7gpz w-4bwt pv7FM+ xx4rc+
13.110 pU7pux lt4+ho xt4stg Tv7vwy iz7gzs ut7clv yj7dyh xt4FPz pj7Fux yT7Zg- V+4g-o
13.121 tR57-u C-7cg- ql7gg- yw7f-g
14.000 m21Y1A EW0gY0 4q0oe0 WH12A6 0y02a6 D80AZ0 q10Cc0 We12Q2 Gm14e6 q40C16 4Q0AW3
14.011 Wm14aA 0T02g2 4q0gA0 KO0i88 0w04aA mK0YX4 1m1Ae4 KW1GS4 0N04w0 Gn02I3 4q0Ae4
14.022 CO0AW3 AO0YW6 h00g0A i10AW6 q10iA0 i102e6 GX1Ya8 1X1Ae8 321mI2 Gg0Yg0 0w02e6
14.033 4P0Ce1 0d04u8 GX1YWA q10GJ4 q20gI0 0u14Y6 Ge1aW6 4f0mK4 0E18J4 0w02Y6 0Z18aA
14.044 4E0Ce2 0R04e5 Wu0Ae1 4L0C92 aO0aO8 0T0YW6 K30A1A q20C16 J40YWA GO12u4 C30gm0
14.055 B10GS2 W512XA Gu02eA 4e1gI0 4S0iY0 WE02c1 m21Y94 qG0g24 KH0ie0 0U02o8 iw0fk4
14.066 ye17B6 qn1fw8 hx3Nks -E3-gg sl3-gi xh3tEj Rz3Ntq -S3-Yk UV3D+k Rx3NX- -R2tho
14.077 -c3-go +j3kxg hl3tki wl3g-o -f3-go c-3-go xV2gw+ jV3g+p -q3-Ap -u3D-g xN3lwu
14.088 c-3gg- lz2VJp P-3ZNz u-3Nxo xx2gwz -n3-gq ly3VW- Rx3thi Vk3fkz -u3Vko pl37Vr
14.099 xw3vzu q-3fwt -o3-gg t+2Vko Rt3tqs zF3hxi -n3-og VT3-Cw Rx3tG- n-3bwl lR3VXt
14.110 tz2Fzo xh3gxj ll2NNh lv3-ap jx3-Ay hl3Nti xt2tho F+3-Yp -R2RRp h+3N+i rz3zBp
14.121 -n3-uq +h3lko xd3Ncl +d3+wo -o3Vjg Z-3-go B-3tLj
15.000 i48i48 gW1gW1 YW6YW6 gW1gW1 C1AC1A 46A46A Ym2Ym2 8e58e5 In0In0 gY0gY0 A23A23
15.011 Oe1Oe1 YG6YG6 gI0gI0 OK1OK1 IWAIWA iW1iW1 u06u06 KWAKWA I98I98 0V00V0 A25A25
15.022 qW2qW2 mW3mW3 m13m13 C16C16 mI4mI4 g0Ag0A qW8qW8 A52A52 AE0AE0 uA0uA0 aWAaWA
15.033 o21o21 WM1WM1 Ge6Ge6 CWACWA 4p04p0 g21g21 gF4gF4 VhuVhu p7zp7z UjhUjh -mh-mh
15.044 +Bw+Bw jyhjyh pqlpql xwoxwo bwzbwz +hg+hg JzpJzp wvhwvh RzuRzu -ig-ig tyqtyq
15.055 tqhtqh tputpu QsxQsx NpwNpw NSxNSx LwtLwt wTkwTk -Ah-Ah PtwPtw puzpuz ZwzZwz
15.066 wypwyp -Ih-Ih di+di+ dUhdUh
16.000 440Wc2 180A34 900g88 0C0Ge3 820eWA C00A83 G20e68 Y00GL8 0C0OI8 480Of0 500K62
16.011 W20aK8 8208M1 O00g28 600O64 0C08IA 420WL8 120A38 600O68 060Aa8 4208J4 180qY0
16.022 900e38 030eI8 420WJ8 220qK0 900I64 180O26 W208M4 C00A31 C00GN0 W20uG2 8200t0
16.033 500o28 C00I68 a00YW9 W208M2 840K34 K00u48 W20iW4 420eE0 e00u28 0304AA G202Z8
16.044 410OI1 0C02o2 K00I38 220CI4 0302S8 a00qI0 120e68 X00mK4 0C08M8 G80i22 500g28
16.055 03026A K00OA1 180g22 K00g28 0C04c2 420KK8 K00a64 C00u28 W40qA0 0308M2 H00C58
16.066 e00o28 m00WY3 PC0wM2 +00vp0 3B0Uc2 BC0QV0 h40v36 BC0Lf3 3E0gg9 730-03 KE0fg6
16.077 w20+I8 p20xH2 730gf5 F807R4 760hJ1 DC0gg9 jV0pRy xT0jlg vV0g-o yV0v+o xT0+hu
16.088 pV0jUy yV0DVj xT0jFj rV0cVh NV0vZ+ VT0+Bh TV0+wo xU0B-u lT0xBh TV0c-o RV0Jk+
16.099 VT0+hg vV0pxo vV0cVp lU0+ko -S0fVr sV0rzg zT0TFk VU0c-q yV0P-o xU0slg -S0Z-o
16.110 rV0lpu lU0+Bk -S0f-q FV0jlu VT0thi vV0g-u lT0vBt RV0rxo zT0jxq VT0E-i xT0klo
16.121 jV0k+i tU0p7+ lT0zBs rV0f-u pV0p5- tT0Ulg
17.000 LW0C13 K60eO2 GP0Wa3 YX0GKA cG0gm0 n10Y91 GM0WO3 PW0q0A IH0A83 b10K32 4Q08a3
17.011 OX0Y29 6I0293 P402J8 WQ00f3 S01W3A mH0233 L40KH8 6O0YW3 Q01O15 mK0q03 M40oG2
17.022 WP08Y3 f012AA HI0eq0 2918e6 1Q08e3 HX0A2A cG0i09 q10K32 1P04Y3 H11I26 WJ0W35
17.033 S20uG2 SG0o03 K11g0A KH0e13 4f04Y6 4Q02O3 b01g06 6H0A83 550YI2 GE00s1 bW0A1A
17.044 1L0893 L10g22 0R00g3 4g08AA cG0im0 5C0AW3 WM00J3 me0W3A GJ0u03 M40iG4 HO0eW3
17.055 L01A2A AH0e23 L10i21 mO0WX3 SW0I23 iG0u03 550CI2 IO0aW3 uW0g0A QG0u03 S40gG2
17.066 0R00g3 g01i0A 7B1Mg3 t50VA2 t50rY3 t60kQ8 zs3rPx J-3cwx ht3MNx rt3fN+ r+3Pvx
17.077 Vr3+Ox -B3+ho r+3gpt xr3hJx B-3Pwl rt3ZRx -D3zvq r+3gvl Vr3+Ix J-3fwl lr3UJl
17.088 zF3wxg rz3gst ts3BRz -D3zpo J-3fwl Nt3wQx -B3zhq p+3gwx pt3ZRx VF3zwu r+3fwl
17.099 tr3dJl -B3xhg Nz3kol Rt3sQt L-3Pvx -i3xnk xF3vxg L-3gwx Vr3+Il xF3kxo 7-3Jwx
17.110 pt3ZRx r+3frt
18.000 h00gA0 P40O15 0g1i28 mH0iA0 0n12u4 5X0WeA c10mI8 mK0Gb1 9W1o06 0s0W56 3C0GIA
18.011 4C12Y3 YK0o24 6810E9 0n1Oi0 iG0KW6 Y60qO0 0R0OW6 8D00+0 8Q0oC0 gG00c6 8f00P9
18.022 Ga1eGA eO0Ya4 0n1aWA c80e46 E10A2A aW1Ao0 710g0A 3Y04w0 mH0IC8 c102v0 WS0aA4
18.033 WL0AL0 Ge1AW6 8S0q03 8m1CWA mY00Q6 0Q1WeA 4J0A85 8H1We3 AH00EA 0g1A8A BG04Q4
18.044 Wa1We6 9A0o44 4a1e26 3O0YO8 0U0AW3 Gu0g0A 4C1m38 0n1278 N00ae1 mO0CZ0 WE0AO8
18.055 4H1eD0 0M1I8A 6e0AC2 M20I68 8Q0AI2 d00I2A 1O1YH8 B20iA0 m30q84 Z10iY0 Om0e25
18.066 710CE0 o40WF0 xk3-go zh3c7- -E3tso tV2tBy Z-3xPk Z-3g+h d+3gwx pl3lQp -R2gUt
18.077 xh3wlo -c3bg- px3f-g Uz3-go p+3xZw -u3Uwh Fx3wg+ dt3Mwx -f3pf+ Vs3tex J-37f-
18.088 L-3pyk B-3hgx t+2hFh Z-3ff- pt3Zwx -j2gZ- p+3crt xd3-Ap pz3gsx th3F+o Vd3lko
18.099 zh3xko J-3bg- i-3f-g +T3v+i -D3Plh -o3duz ly3Fkv xd3plu -N2TFh
19.000 700i24 K20WE8 aG0We6 0S00g6 C10WJ1 4m0AJ0 aG0WO6 WY00gA S00iC0 460WOA 4C0C34
19.011 0o00gA i00iA0 K40i21 4m0Wa6 0M00gA C10AE0 2O0We5 4I0AM0 0M00gA C10gC0 4K0WYA
19.022 700Wy0 W500gA C10iC0 a10Wu1 4m0W6A 0M00gA GK0C2A E004e6 a40g09 0M00g6 C40i28
19.033 KW04eA 450WE8 0c00gA C10Wf1 4m0iY0 4C0Wo8 0M00QA C80AI4 KG0iA0 CW0iO0 0M00E6
19.044 S00g05 450C38 KW0We9 0M00Q6 CG0WJ4 4K04E8 KG0WB4 WX00w4 700CE0 B00C31 KW0IA2
19.055 0M00g6 7002Q2 460WIA KW0WeA 0c00QA GY0g09 700WeA 4O0WYA 0M00gA C10Ag0 a20gA0
19.066 4H0WA5 WY00gA -f1g-g tU1gxw -71glk lh1-gg N+1vJ+ -g1g-o ly1Plv Nl1g+w -o1g-q
19.077 th1g+v Vr1fls ld1g-o NV1fE- VF1fVs tr1vps -o1f-o tp1f-o yl1gwx -J1f-g -c1c-u
19.088 N+1vFw Vy1fF+ F+1fxh N+1fc- -71flw N+1ghz yz1Pw+ -S1gVr 7-1gh+ tR1fs+ -Z1ftw
19.099 yl1Q+k VT1gVr N+1fh+ yl1gRl -q1fVj Vy1fRl tv1+Dh -n1Z-g yz1fs+
20.000 KW1AK8 i20CD0 CW1e13 aA0AC8 4S04XA 0f1g88 CH0a94 4E0Om8 S10Im2 Wa14C6 y00aD0
20.011 4e1YK8 4E0mY2 0g10Z6 eH0Y38 4Y1YG3 K11eGA 0b12i1 CA0Kn0 aO0AI2 aW1OGA G61im0
20.022 i10K91 4P0Y83 4I1g28 f10gA0 921AB0 4m10D9 WS0GT0 i800EA 0T0m51 4D0ae4 1m1Y1A
20.033 m30GM2 Ge18A9 4Z0Y4A y00CG6 GP0g44 5O0i06 4E0YWA Ke0eC4 Gm1gO0 SW0an0 4A1YG3
20.044 4n0KGA mm0ge0 CK0e51 4i0aW6 4e1W5A mI0i84 8C1C13 aO0YG6 eO0OW6 Cm0iC0 i01O54
20.055 470AGA SW0C83 S10o06 i40C91 C60Y43 4M0mO8 0r02YA 5C0Gu1 4A1KW5 Gq08O9 Ga1WO3
20.066 CW1i42 4X1C89 SQ1vY6 yq0wg8 i-3P-g -Z3wto th3NEl S-3-ug -P3VMy N-2dkj -w2+kg
20.077 tp3p+u Vk3wNv Nx3kwp yl3g-i -o3lko Nt3dwv -L3tko ts3kkv tt2gxp -p2wlo i-3t3z
20.088 td3k+i Vd3vFp +T3d+o S-3gj+ -p2vhp zd37Vv y+3wgt -g3lQs Nz3hwv yl3fxh Vw3hFp
20.099 Nl3dwv dx3rlo zh3bVv i-3-uq -f3csx xN3hUy -P3Uto c-3glw Vd3tko
21.000 Ga04X6 8A00f9 2C0uA0 0D0K31 7004e6 0g0u28 J00i06 WC0YS0 7004eA 0D00t0 Y10A85
21.011 8K0gA0 Q002OA 9G00T2 4A04D1 0D0mC1 340IJ0 eG00x0 K400f6 8A0mC1 WA02Y6 XG02b8
21.022 u004Y6 6G00c3 i00oA0 0M00L5 q00Gf8 GC04Q2 q002P2 L00mW9 X108Y3 0D02u1 0o0GA6
21.033 6W0gC0 450Ge6 u00Gu2 Wm0iY0 0D0em1 a80W66 YG04q1 4m0o06 150q05 A10AG6 G50gW2
21.044 Y80g24 8Y0Y86 0B0iC0 mG00b3 4m0q84 Y402X3 Gm0Ya2 450qm0 A80g0A 1m0Ku0 700CWA
21.055 m104j0 0q0g24 G30IW3 7004eA 0E0g41 W50IW6 m10C16 W50aB0 3G0WL1 450IO2 WC0CG3
21.066 4C0aWA 2a0GA6 ls1ff- xy1xI+ Vp1bE- Z-1jlu tp1VXz xN1cQ- Fx1Rvk -E1wcl xj1Vho
21.077 f-1cwl pz1dkv 7-1Qzp -o1g-o yx1Vik ts1Nnz i-1tpu dt1J+j Vs1Tlu pz1pwv -q1vdh
21.088 hx1b+w Z-1tEv yz1Jlh xp1fw+ q-1-iu Z-1Qw+ tp1gg- VU1cwl dt1wBl zs1Qwx tT1-gg
21.099 -o1c-o yt1-ev -B1ta+ lp1Ek+ N+1+gp -71Dk+ -b1rsp
22.000 C40WB2 460C89 J00CZ0 0B00gA 340CC8 430KWA 700g0A 0700g3 C20WXA X80GHA a10o06
22.011 W600g6 150KI4 460mG3 C80gA0 320Ge6 310A45 450CW3 340C34 0B00gA 430Ce1 490Cm2
22.022 i00A16 0700g6 450We3 2502Y9 C20CC4 0B00QA J00WO6 460WA3 380C4A 0B04e5 a10WY6
22.033 E00aB0 J00iA0 0B00g6 460WD2 D00a86 700iI0 0700Q3 450C26 a40AW3 q00A2A 0B00gA
22.044 460g84 430G93 S00CW6 0700gA 450iW2 4A04I5 J00g21 0700gA S00CB0 2902Y6 B00mM0
22.055 0B00f5 C40AC2 4A0Gf1 Z00gC0 WA00gA 340WB4 4A0Go4 Z00CZ0 0700fA 340Ce2 4A0GAA
22.066 490gW4 0700Q6 tz0Q+w -v0f-u tl0frl -p0Z-g V+0f-u N-0QUl t+0whv tz0ZUx -w0gVk
22.077 tt0f+p F-0gdt -w0fNl N-0wZl -v0glw lz0wNy d-0syp Vz0lhu N-0vil N-0Fww tx0wks
22.088 Vt0gtw d-0vix -v0g-i t+0Qk+ -h0Qjx -k0fFt tt0Qkl -p0-qo -v0gF+ t+0gUt -p0gVk
22.099 tl0f+p -h0vFh -v0fF+ tl0vxg Vl0wjv N-0fkx -h0c-u
23.000 4C0WM1 D00ID0 4O0IS0 C102E8 a40W72 0P0g09 3102o1 700i21 700A83 700i24 700CE0
23.011 K20AX4 700u84 0E0aZ0 WO0YO1 a10C26 C200N2 4C0g06 7008c1 0E0Aa4 B00Ic0 0Q02C5
23.022 7008S1 4H00Q5 C10qI0 P002S4 C40i06 4O00g6 C108T0 0P00gA CG0OB0 a20Ae1 J00im0
23.033 0B0IW9 K10iC0 S00A26 700CB0 WK00g9 700C34 2I08a3 GH0Wi2 CG04N0 4504P1 4300QA
23.044 K100gA G500g6 700mK1 4H0Wa6 C10o03 700AG9 2H0A2A 490mm4 070oW8 S00i48 S00i41
23.055 Y200gA K40OW3 0M00E3 340i41 2I02S8 0B0W96 WC0iC0 4O04u1 4O0u88 4O0CW3 m10W5A
23.066 S00CW5 e204a6 aU0bQ3 ZL0bEA iQ0cf3 Vx0DFx -v0s+g tt0M+h V+0fVw tx0tDr -v0Fdj
23.077 t+0tyo xx0w+o -v0Utg Vx0+Dh xz0-Ov tx0vvp -w0+ho y-0b+p t+0lMh Vt0Ezs -w0zJh
23.088 t+0Fft t+0ckt lx0+Ep t+0Pwx tx0FUh d-0Zvx t+0-Ck tt0sjh -v0zko t+0J7- -v0clk
23.099 R-0sNh y-0bxy -v0ch+ R-0pFy tx0vFr -y0gM- -y0zDp
24.000 C80IQ0 1I0O16 J00AY2 8602e3 1C0o24 q00A61 0Q04e6 WO0Ob0 4C02q8 P00O29 0Q0Ge6
24.011 460Wv0 a20ie0 m40A45 WO0aC1 m10GI3 0Q0g48 8K0Wh0 OG04u2 070IO2 a20A29 q008eA
24.022 460Cu0 8O0CZ0 i00CWA 1A0Ii0 310CM0 4O0874 S00g88 8K0o21 Z000Q6 8C08Y3 S00AWA
24.033 G304c1 O40aP0 0M0GXA a200EA 8C0mY8 0L0KW6 0Q0AX4 a20iC0 1O0Ki0 Z000f5 0700U8
24.044 620YW3 620mL0 Z000Q3 0Q00BA C200g6 Y202p0 WO0qC0 8O02k0 L00eg0 3G0Ie4 J004P1
24.055 X202K6 WO0IW6 X802HA 3G0O94 WH0W5A C20C26 C40OS0 4O0OB0 1A00JA S00g28 1H0K13
24.066 0J0q21 GO0a68 h-0wa- xx0tY+ l+0c+h V+0hdv V+0Mvt l+0-gq x+0flp p-0rzg -w0F+g
24.077 F-0NB+ -w0lyo -w0fwt p-0jlo p-0pxo xx0gxw xx0zhu xx0Rvj -w0P+h x+0UTj N-07s+
24.088 -w0fVh xz0+3l R-07dx tx0Fgz p-0bwt Vx0BQ- -w0Fqz lx0xuh -w0fzp x+0Ucz p-0dUw
24.099 -w0g-g d-0Fux lx0g-g xz0bh+
25.000 h00GX3 E80o81 Gq00PA 4q0GOA K60GXA WE00w1 Wq00c6 2o04a9 WD00U1 f10mE0 S40mf0
25.011 j00uA0 B40iY0 Wq00Q6 A50Wy0 4S0Ge5 OC0WXA W700E6 me00D5 B10gC0 B20gA0 Gn00r8
25.022 GQ00P6 HA02u4 q10Gb4 w000w8 mO00h8 2q04e6 KC0g05 Wq00g5 Om0WHA 1S08eA Om0WH6
25.033 GB0aC8 Gq00b6 1f0Ge3 KC0GZ1 HH0G95 Gi00P6 2g02O6 BW0gW1 Wo00U1 EW0mf0 4g02u8
25.044 4o0Ge6 CI0ma2 Gq00bA h00oA0 Cm0mWA Wc0m62 S10mE0 h00gA0 KX0g24 Wo00w1 GB00b6
25.055 n20G71 K50Gj0 WE00k1 9m00JA h00uA0 B80oG1 WJ00s8 Cm0aW6 1S02e9 B80iG1 8q0o06
25.066 i20mJ0 j00aB0 -v1vDl R-1fxp -y1vRh h-1Z+p -r1ptg R-1f+p -s1wlo xt1f-g xt1f-o
25.077 R-1g+h Vt1vzo xx1fVy -w1vxg tt1flh xx1Zxh -r1vFp -v1vFj -r1rlg Vx1krh xx1fVh
25.088 Vt1wzo l+1swh xt1ZFx Vz1vjs -w1vFh R-1czj xt1f-g xt1f-g xz1clp tx1wUh R-1gzk
25.099 -s1wtg R-1gzh -y1wpp xt1f-o
26.000 2n08e6 h00iA0 B40ie0 8q02u8 3m0Ww0 Wq00g3 B10gC0 1M02i2 8700g6 Wq00Q6 h00uA0
26.011 4f0oI0 u10WF0 WL0AK4 B40ie0 1S02e5 8E0Wu1 390m31 B40im0 4q08e9 B40WaA Wo00k4
26.022 D80o21 8q02u1 1D02O6 k00uA0 C90A91 2q0Wa3 J40Af0 Wq00gA OC0Wj0 8E0Wu1 J20W72
26.033 Wq00g3 3a0g06 4D08q8 8f0CO4 WS00g9 J10gA0 870WS1 8q0Wu8 O90Aq0 B10AD0 1c0Wu2
26.044 8D0WK3 HI08P1 IA0496 1q0Gu1 8D02C6 WP00QA Wq00c6 4E02u8 8D0W3A KI0GP4 J10iC0
26.055 4i0Ge6 e60Au0 Wb00cA B80o81 8Q0GeA 1c02O6 h00iA0 SW0g81 2Q04eA 350C1A h00iA0
26.066 Im0GX6 Z202KA Vm0wX9 hL0fM6 Vt1dzu xt1g-g h-1vjp tt1Q-o -r1wlq xt1gVh h-1f+v
26.077 x+1fxp h-1g+p xx1fVp Vt1wlo xt1Q-u h-1Q+v xz1flp -y1vhv xz1glh Vz1wrv Vt1wzo
26.088 xt1gVp d-1wjk xt1fVp -r1vxg V+1wjp xt1g-o h-1fkl xx1gVv -s1Uxq h-1g+h xt1f-o
26.099 -r1wli xt1flp h-1f+h xt1fVh
27.000 e100Q6 6G0A1A Z008O5 580q44 J00GK6 0M0GT0 G30Wb4 0M02I9 8O0qA0 910GS8 8O0CW9
27.011 GO0Wg1 0P0AE0 WO0OJ0 070iY0 0Q0aI4 O40Y26 u00g44 4H0G56 6102g8 3G02n8 4O0AC8
27.022 380O34 W50C91 320CB0 0E0I2A C40e8A 540G9A 340eC4 I10O26 340Am1 310C26 3G04P4
27.033 WO0ab0 C80Wg2 m40A1A 920m26 0Q0A16 0P0g06 f00aI4 8O0Y86 230Wi8 c00We9 0P0q06
27.044 J002a6 X20CH1 8O0u05 m204Y5 0Q0KWA 310WeA C10A29 AG0Wu4 q002YA X20A26 X40AW6
27.055 320Wb4 6G0CI2 C80aW5 0P0ag0 910OI8 0Q0iG4 GK0G78 0Q0WX9 1C0mJ0 G30WO5 G902E8
27.066 320A54 Z000U2 xx0fwx l+0k7l -w0sX- xx0vFy xx0lDp Vx0gRl N-0+Yl xx0vdr h-0toh
27.077 -w0g+p p-0L-o lx0wPz x+0Vaz -w0gth xx0-gg Vz0f+h -y0jyp l+0Fhy F-0cJ- Vx0Jw+
27.088 p-0hcl -w0tJj p-0da- xx0TPz -w0DU+ p-0v+g R-0hdy V+0vut tx0+hg tx0D7- -w0+Lh
27.099 h-0b-o p-0gM-
28.000 C40A64 M00Ga3 700iC0 0M00g9 C20CX8 2O0GA6 4I0AW5 0B00gA K40CP0 B00WQ1 4C0Am4
28.011 0E00gA 4C0Cm2 E00Wu1 C80g21 0J00g6 4O0Cg0 700Wg8 B00W72 0L00g3 4O0Gq4 1O0IB0
28.022 i00C64 0P00Q5 C104O6 700m38 460We9 W308O6 C20AY2 D00CB0 J00AJ0 0P00g3 Z00i28
28.033 2I0WY5 380WY3 0Q00g5 4H0gW1 4A0Go8 4O0CG6 0E00g5 a20Co0 4K0WI3 i00Ae2 0Q00g9
28.044 K40CC1 4O0gA0 B00A58 0E00g6 450CQ0 4C08S1 CG0OI1 0M00Q6 S00WR0 460WQ1 B00gC0
28.055 0L08B1 C40Ae1 4O0WI5 450WY9 0L00gA K40AI1 I10Gu1 380AK2 1K00d2 4O0AO2 430WY6
28.066 340WR0 9800g6 F-0gxh Vx0d+i tx0gxr N-0thg -w0gjz N-0gsx V+0gth l+0gwl V+0f+p
28.077 N-0wFy Vx0flj tx0gVp lx0gVj N-0vlu V+0fth -w0vBl tx0g-o -y0gh+ V+0wux tx0g+h
28.088 Vx0wEl t+0f+h tx0fhl d-0vpk tx0gVk lx0vUv -w0gxr tx0pgx d-0vFv Vx0gxp N-0vJz
28.099 V+0g-i -w0wFj
29.000 L400h4 740iA0 8q0Wf2 0s0K58 0s0Oe4 Q10AQ0 B800w2 IH0q24 8o0iW4 7104K6 WB00cA
29.011 Ym00R8 4q0O54 710CB0 8u00BA CH0m19 e602E4 Q10I16 0F0Wy0 5m0W78 9602X6 Q20g0A
29.022 8q08Q1 y00u24 3m0aWA BW0CB0 1u04e6 0T0Ca8 0s02K6 P40CE0 Wn0496 0k0a98 a50YH4
29.033 J10iA0 eC0GC3 0v0mW9 Wq0W96 710oI0 1D0a34 0r00b5 O30Ce4 P40C2A 8q0Ki0 0v04X5
29.044 Gq0i44 Q10oA0 1u04e6 0F0AO4 Wo02B1 Q10oI0 0w00g6 p002q4 em0CW6 7W0oA0 KC0e13
29.055 d00C68 W70WB4 1E0a86 Im0a16 0w0m94 2q0K16 gW0239 T004C6 Wu00MA T00YB0 EW0YH1
29.066 1u0eC4 590K34 LT0fg6 Fi0sb1 pD0-81 -v1zyo -r1hFy lz1+hu +t1Dvz p-1xhg xt1r9-
29.077 F-1ghz xt1loy p-1rgl zt1fg- h-1sol xt1fg- h-1l5z zt1MB- zt1rxg lx1bE- Vz1z5t
29.088 xt1Qg- +z1wFp +z1xho ++1vSx -r1Mg- Vz1kBz lz1Qg- lz1j7z -p1M+h zz1zQp xt1cf-
29.099 zt1VQp xz1Pg-
)";

// Expected Table D.1 counts (beta=0, beta=1, beta=3) for t=1..29
static const std::array<std::array<int, 3>, 30> EXPECTED_INDICES = {{
    {0, 0, 0},
    {34, 17, 63}, {51, 4, 63}, {55, 0, 63}, {55, 0, 63}, {55, 3, 62},
    {58, 0, 62},  {58, 0, 62}, {58, 3, 62}, {61, 0, 62}, {61, 0, 62},
    {61, 4, 60},  {65, 0, 60}, {65, 0, 60}, {65, 3, 60}, {39, 1, 30},
    {68, 15, 44}, {68, 4, 40}, {68, 0, 40}, {68, 0, 40}, {68, 2, 38},
    {68, 0, 38},  {68, 0, 38}, {68, 3, 35}, {68, 0, 35}, {68, 0, 35},
    {68, 2, 33},  {68, 0, 33}, {68, 0, 33}, {68, 3, 30}
}};

// ============================================================================
// Utilities
// ============================================================================

inline int dec64(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'A' && c <= 'Z') return 10 + (c - 'A');
    if (c >= 'a' && c <= 'z') return 36 + (c - 'a');
    if (c == '+') return 62;
    if (c == '-') return 63;
    return -1;
}

inline std::pair<int, int> euc_div(int a, int m) {
    int q = a / m;
    int r = a % m;
    if (r < 0) { r += m; q -= 1; }
    return {q, r};
}

inline i64 mod_pos(i64 a, i64 m) {
    i64 r = a % m;
    return r < 0 ? r + m : r;
}

inline int beta_cat(int t, int x) {
    if (x < t) return 0;
    if (x == t) return 1;
    return 3;
}

inline bool is_rec_case(int t, int r) {
    return (t == 15) && (r >= 2) && (r <= 58) && ((r & 1) == 0);
}

inline int H_val(int x, int r) {
    return G_ARR[r] + 15 * std::min(T_ARR[r], 3 * x);
}

inline int sigma_val(int x, int r) {
    return H_val(x, r + 1) - H_val(x, r);
}

inline i64 tot4(const Vec4& v) {
    return v[0] + v[1] + v[2] + v[3];
}

inline Vec4 add4(const Vec4& a, const Vec4& b) {
    return {a[0]+b[0], a[1]+b[1], a[2]+b[2], a[3]+b[3]};
}

inline Vec4 sub4(const Vec4& a, const Vec4& b) {
    return {a[0]-b[0], a[1]-b[1], a[2]-b[2], a[3]-b[3]};
}

inline Vec4 diff4(const Vec4& a, const Vec4& b, const Vec4& c) {
    return {a[0]-2*b[0]+c[0], a[1]-2*b[1]+c[1], a[2]-2*b[2]+c[2], a[3]-2*b[3]+c[3]};
}

inline Vec4 circ_mat_mul_col(const Vec4& col0, const Vec4& v) {
    // A_{r,c} = col0[(r - c + 4) % 4]
    Vec4 out = {0, 0, 0, 0};
    for (int r = 0; r < 4; ++r)
        for (int c = 0; c < 4; ++c)
            out[r] += col0[(r - c + 4) & 3] * v[c];
    return out;
}

inline Vec4 circ_mat_mul_row(const Vec4& row0, const Vec4& v) {
    // B*_{r,c} = row0[(c - r + 4) % 4]
    Vec4 out = {0, 0, 0, 0};
    for (int r = 0; r < 4; ++r)
        for (int c = 0; c < 4; ++c)
            out[r] += row0[(c - r + 4) & 3] * v[c];
    return out;
}

inline Vec4 mod4_vec(const Vec4& v, i64 m) {
    return {mod_pos(v[0], m), mod_pos(v[1], m), mod_pos(v[2], m), mod_pos(v[3], m)};
}

struct Vec4Hash {
    size_t operator()(const Vec4& v) const noexcept {
        u64 h = 1469598103934665603ULL;
        for (int i = 0; i < 4; ++i) {
            h ^= (u64)v[i] + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return (size_t)h;
    }
};

struct Key4 {
    int delta, B, C, r;
    bool operator==(const Key4& o) const {
        return delta == o.delta && B == o.B && C == o.C && r == o.r;
    }
    bool operator<(const Key4& o) const {
        return std::tie(delta, B, C, r) < std::tie(o.delta, o.B, o.C, o.r);
    }
};

struct Key4Hash {
    size_t operator()(const Key4& k) const noexcept {
        u64 h = (u64)(k.delta + 2);
        h = h * 1315423911ULL ^ (u64)(k.B + 100000);
        h = h * 1315423911ULL ^ (u64)(k.C + 100000);
        h = h * 1315423911ULL ^ (u64)(k.r + 16);
        return (size_t)h;
    }
};

inline void set_role_bit(RoleBits& rb, int bit) {
    rb[bit >> 6] |= (1ULL << (bit & 63));
}

inline bool get_role_bit(const RoleBits& rb, int bit) {
    return ((rb[bit >> 6] >> (bit & 63)) & 1ULL) != 0;
}

inline int popcount_role_bits(const RoleBits& rb) {
    int s = 0;
    for (u64 w : rb) s += __builtin_popcountll(w);
    return s;
}

// ============================================================================
// Parsed construction structures
// ============================================================================

struct StageEntry {
    uint32_t D = 0; // k_t bits, LSB first
    uint32_t E = 0; // 18 bits, LSB first
};

struct BitTables {
    std::array<int, 31> stage_start{};
    std::array<bool, 394> in_W{};
    // For t=1..29: index table sorted by (beta, r)
    std::array<std::vector<std::pair<int, int>>, 30> idx_pairs;
    std::array<std::array<std::array<int, 68>, 4>, 30> pair_to_idx;
    // ordinary[t][idx] and odd_entry[t][idx]
    std::array<std::vector<StageEntry>, 30> ordinary;
    std::array<std::vector<StageEntry>, 30> odd_entry;
    int total_ordinary = 0;
    int total_replacements = 0;
    bool parse_ok = true;
    std::string err;
};

BitTables build_bit_tables() {
    BitTables bt;
    int pos = 0;
    for (int t = 0; t < 31; ++t) {
        bt.stage_start[t] = pos;
        pos += K_STAGE[t];
    }
    if (pos != 394) { bt.parse_ok = false; bt.err = "sum(k) != 394"; return bt; }
    bt.in_W.fill(false);
    for (int w : W_ARR) bt.in_W[w] = true;

    for (int t = 1; t <= 29; ++t) {
        for (int b = 0; b < 4; ++b) bt.pair_to_idx[t][b].fill(-1);
        std::set<std::pair<int, int>> ps;
        for (int x : ALPH_A) {
            for (int r = 0; r < 68; ++r) {
                if (is_rec_case(t, r)) continue;
                int s = sigma_val(x, r);
                ps.insert({beta_cat(t, s), r});
            }
        }
        bt.idx_pairs[t].assign(ps.begin(), ps.end());
        for (int j = 0; j < (int)bt.idx_pairs[t].size(); ++j) {
            auto [b, r] = bt.idx_pairs[t][j];
            bt.pair_to_idx[t][b][r] = j;
        }
        int c0 = 0, c1 = 0, c3 = 0;
        for (auto [b, r] : bt.idx_pairs[t]) {
            if (b == 0) ++c0;
            else if (b == 1) ++c1;
            else if (b == 3) ++c3;
        }
        if (c0 != EXPECTED_INDICES[t][0] || c1 != EXPECTED_INDICES[t][1] || c3 != EXPECTED_INDICES[t][2]) {
            bt.parse_ok = false;
            bt.err = "Table D.1 mismatch at stage " + std::to_string(t);
            return bt;
        }
        bt.ordinary[t].resize(bt.idx_pairs[t].size());
    }

    auto parse_entry = [](const std::string& tok, int kt, StageEntry& out) -> bool {
        if (tok.size() != 6) return false;
        int d[6];
        for (int i = 0; i < 6; ++i) {
            d[i] = dec64(tok[i]);
            if (d[i] < 0) return false;
        }
        uint32_t v1 = (uint32_t)(d[0] + 64 * d[1] + 4096 * d[2]);
        uint32_t v2 = (uint32_t)(d[3] + 64 * d[4] + 4096 * d[5]);
        out.D = v1 & ((1U << kt) - 1U);
        out.E = v2 & ((1U << 18) - 1U);
        return true;
    };

    // Parse STAGES_RAW
    std::array<int, 30> filled{};
    filled.fill(0);
    std::istringstream iss(STAGES_RAW);
    std::string line;
    while (std::getline(iss, line)) {
        std::istringstream ls(line);
        std::string addr;
        if (!(ls >> addr)) continue;
        auto dot = addr.find('.');
        if (dot == std::string::npos) { bt.parse_ok = false; bt.err = "bad stage addr " + addr; return bt; }
        int t = std::stoi(addr.substr(0, dot));
        int j0 = std::stoi(addr.substr(dot + 1));
        if (t < 1 || t > 29 || j0 != filled[t]) {
            bt.parse_ok = false; bt.err = "stage address mismatch at " + addr; return bt;
        }
        std::string tok;
        while (ls >> tok) {
            if (filled[t] >= (int)bt.ordinary[t].size()) {
                bt.parse_ok = false; bt.err = "overflow at stage " + std::to_string(t); return bt;
            }
            if (!parse_entry(tok, K_STAGE[t], bt.ordinary[t][filled[t]])) {
                bt.parse_ok = false; bt.err = "bad entry " + tok; return bt;
            }
            filled[t]++;
            bt.total_ordinary++;
        }
    }
    for (int t = 1; t <= 29; ++t) {
        if (filled[t] != (int)bt.ordinary[t].size()) {
            bt.parse_ok = false; bt.err = "incomplete stage " + std::to_string(t); return bt;
        }
        bt.odd_entry[t] = bt.ordinary[t];
    }
    if (bt.total_ordinary != 3263) {
        bt.parse_ok = false; bt.err = "total_ordinary != 3263"; return bt;
    }

    // Parse REPLACEMENTS_RAW
    std::set<std::pair<int, int>> seen_rep;
    std::istringstream riss(REPLACEMENTS_RAW);
    std::string addr, tok;
    while (riss >> addr >> tok) {
        auto dot = addr.find('.');
        if (dot == std::string::npos) { bt.parse_ok = false; bt.err = "bad rep addr"; return bt; }
        int t = std::stoi(addr.substr(0, dot));
        int idx = std::stoi(addr.substr(dot + 1));
        if (t < 1 || t > 29 || idx < 0 || idx >= (int)bt.odd_entry[t].size()) {
            bt.parse_ok = false; bt.err = "rep out of bounds " + addr; return bt;
        }
        if (!seen_rep.insert({t, idx}).second) {
            bt.parse_ok = false; bt.err = "duplicate rep " + addr; return bt;
        }
        if (!parse_entry(tok, K_STAGE[t], bt.odd_entry[t][idx])) {
            bt.parse_ok = false; bt.err = "bad rep entry " + tok; return bt;
        }
        bt.total_replacements++;
    }
    if (bt.total_replacements != 80) {
        bt.parse_ok = false; bt.err = "total_replacements != 80"; return bt;
    }

    // Verify E_15 == D_15 for all direct entries at stage 15
    for (size_t j = 0; j < bt.ordinary[15].size(); ++j) {
        if (bt.ordinary[15][j].D != bt.ordinary[15][j].E ||
            bt.odd_entry[15][j].D != bt.odd_entry[15][j].E) {
            bt.parse_ok = false; bt.err = "stage 15 D != E"; return bt;
        }
    }
    return bt;
}

// ============================================================================
// Check 1: Ternary Abelian-square obstruction (Section 1.1, Table 1.1)
// ============================================================================

struct TernaryResult {
    bool ok = false;
    std::array<int, 9> tested{};
    std::array<int, 9> surviving{};
    std::vector<std::string> len7;
};

TernaryResult check_ternary_obstruction() {
    TernaryResult res;
    res.tested.fill(0);
    res.surviving.fill(0);
    std::vector<std::pair<std::string, int>> cur = {{"", 0}};
    res.tested[0] = 1;
    res.surviving[0] = 1;
    for (int n = 1; n <= 8; ++n) {
        std::vector<std::pair<std::string, int>> nxt;
        for (const auto& [w, b] : cur) {
            int lim = std::min(b, 2);
            for (int c = 0; c <= lim; ++c) {
                res.tested[n]++;
                std::string v = w + char('0' + c);
                bool sq = false;
                for (int h = 1; 2 * h <= n; ++h) {
                    int cnt[3] = {0, 0, 0};
                    for (int i = n - 2 * h; i < n - h; ++i) cnt[v[i] - '0']++;
                    for (int i = n - h; i < n; ++i) cnt[v[i] - '0']--;
                    if (cnt[0] == 0 && cnt[1] == 0 && cnt[2] == 0) { sq = true; break; }
                }
                if (!sq) {
                    res.surviving[n]++;
                    nxt.push_back({v, std::max(b, c + 1)});
                }
            }
        }
        if (n == 7) {
            for (const auto& [v, _] : nxt) res.len7.push_back(v);
        }
        cur = std::move(nxt);
    }
    const std::array<int, 9> exp_t = {1, 1, 2, 3, 6, 9, 15, 15, 9};
    const std::array<int, 9> exp_s = {1, 1, 1, 2, 3, 5, 5, 3, 0};
    const std::vector<std::string> exp_7 = {"0102010", "0102101", "0121012"};
    res.ok = (res.tested == exp_t && res.surviving == exp_s && res.len7 == exp_7);
    return res;
}

// ============================================================================
// Check 2: Auxiliary word & Path Lemma (Section 2.1, Lemma 3.2, Appendix A)
// ============================================================================

struct PathLemmaResult {
    bool ok = false;
    i64 triples = 0;
    i64 left_tests = 0;
    i64 sign_tests = 0;
    std::string fail_reason;
};

PathLemmaResult verify_path_lemma(const BitTables& bt) {
    PathLemmaResult res;
    if (!bt.parse_ok) { res.fail_reason = "bt.parse_ok false: " + bt.err; return res; }

    // 1. Auxiliary word closure, H_x(68) = 150 + 45x, sigma(30)_0 = 30, sigma(x)_{2j}
    std::set<int> setA(ALPH_A.begin(), ALPH_A.end());
    for (int x : ALPH_A) {
        if (H_val(x, 0) != 0 || H_val(x, 68) != 150 + 45 * x) {
            res.fail_reason = "H_x boundary mismatch"; return res;
        }
        for (int r = 0; r < 68; ++r) {
            int s = sigma_val(x, r);
            if (!setA.count(s)) { res.fail_reason = "sigma(x)_r not in A"; return res; }
        }
        for (int j = 1; j <= 29; ++j) {
            int s = sigma_val(x, 2 * j);
            int exp = (x < j) ? 0 : (x == j ? 15 : 30);
            if (s != exp) { res.fail_reason = "sigma(x)_{2j} category preservation failed"; return res; }
        }
    }
    if (sigma_val(30, 0) != 30) { res.fail_reason = "sigma(30)_0 != 30"; return res; }

    // 2. Appendix A.1: Delta P != 0
    for (int i = 0; i < 68; ++i) {
        for (int j = 0; j < 68; ++j) {
            if (i == j) continue;
            int k = (int)mod_pos(2 * j - i, 68);
            if (mod_pos(G_ARR[i] - 2 * G_ARR[j] + G_ARR[k], 15) == 0) {
                res.fail_reason = "G residue mod 15 vanished"; return res;
            }
        }
    }
    for (int r = 0; r < 68; ++r) {
        if (T_ARR[r] != 0 && T_ARR[r] != 90 && (T_ARR[r] % 3 == 0)) {
            res.fail_reason = "T_r divisible by 3 outside {0,90}"; return res;
        }
    }

    // 3. Appendix A.2: sum(q)=97, L_t endpoints, spreads, last edge not in W for t<30
    int sum_q = 0;
    for (int q : Q_STAGE) sum_q += q;
    if (sum_q != 97) { res.fail_reason = "sum(q) != 97"; return res; }

    for (int t = 0; t < 30; ++t) {
        int last_edge = bt.stage_start[t] + K_STAGE[t] - 1;
        if (bt.in_W[last_edge]) {
            res.fail_reason = "last edge of stage < 30 in W"; return res;
        }
    }

    // Check L_t(x, b, k_t) = q_t + 4[x>t] and spreads for all t=0..30
    auto check_L_spread = [&](int t, const std::vector<std::pair<int, uint32_t>>& items) -> bool {
        int kt = K_STAGE[t];
        int qt = Q_STAGE[t];
        std::vector<int> mn(kt, 1e9), mx(kt, -1e9);
        for (auto [beta, bits] : items) {
            int c = (t > 0 && beta >= 1) ? -3 : 0;
            int acc = c;
            for (int j = 0; j < kt; ++j) {
                mn[j] = std::min(mn[j], acc);
                mx[j] = std::max(mx[j], acc);
                acc += (int)((bits >> j) & 1U);
            }
            int exp_end = qt + (beta == 3 ? 4 : 0);
            if (acc != exp_end) return false;
        }
        int max_spread = (t == 0 || t == 15 || t == 30) ? 3 : 6;
        for (int j = 0; j < kt; ++j) {
            if (mx[j] - mn[j] > max_spread) return false;
        }
        return true;
    };

    // Stage 0 and 30
    {
        std::vector<std::pair<int, uint32_t>> s0, s30;
        for (int x : ALPH_A) {
            s0.push_back({beta_cat(0, x), x > 0 ? 0b1111U : 0U});
            s30.push_back({beta_cat(30, x), x == 30 ? 0b111U : 0U});
        }
        if (!check_L_spread(0, s0)) { res.fail_reason = "stage 0 L_t failed"; return res; }
        if (!check_L_spread(30, s30)) { res.fail_reason = "stage 30 L_t failed"; return res; }
    }
    // Collect all E strings for stage 15 as well
    std::vector<std::pair<int, uint32_t>> all_stage15;
    for (int t = 1; t <= 29; ++t) {
        std::vector<std::pair<int, uint32_t>> st;
        for (size_t j = 0; j < bt.idx_pairs[t].size(); ++j) {
            int b = bt.idx_pairs[t][j].first;
            st.push_back({b, bt.ordinary[t][j].D});
            st.push_back({b, bt.odd_entry[t][j].D});
            all_stage15.push_back({b, bt.ordinary[t][j].E});
            all_stage15.push_back({b, bt.odd_entry[t][j].E});
        }
        if (t != 15) {
            if (!check_L_spread(t, st)) {
                res.fail_reason = "stage " + std::to_string(t) + " L_t failed"; return res;
            }
        }
    }
    if (!check_L_spread(15, all_stage15)) { res.fail_reason = "stage 15 L_t failed"; return res; }

    // 4. Appendix A.3: shared-digit degeneracy check
    std::set<std::tuple<int, int, int>> degen, exp_degen;
    for (int j = 1; j <= 29; ++j) exp_degen.insert({2 * j, 15, 45 * j});
    for (int r = 0; r < 68; ++r) {
        int g = G_ARR[r + 1] - G_ARR[r];
        int a = 15 * T_ARR[r];
        int b = 15 * T_ARR[r + 1];
        for (int t = 1; t <= 29; ++t) {
            int S = a + t - g;
            if (a < S && S < b && (S % 45 == 0)) degen.insert({r, t, S});
        }
    }
    if (degen != exp_degen) { res.fail_reason = "Appendix A.3 degeneracy mismatch"; return res; }

    // 5. Appendix A.4: complete local loop
    std::array<std::vector<std::pair<int, int>>, 68> S_r;
    for (int r = 0; r < 68; ++r) {
        std::set<std::pair<int, int>> st;
        for (int x : ALPH_A) {
            st.insert({sigma_val(x, r), (int)mod_pos(H_val(x, r), 45)});
        }
        S_r[r].assign(st.begin(), st.end());
    }

    auto test_triple = [&](int t_eff, int e, int b0, int b1, int b2,
                           uint32_t s0, uint32_t s1, uint32_t s2) -> bool {
        res.triples++;
        int kt = K_STAGE[t_eff];
        int base_edge = bt.stage_start[t_eff];
        int c0 = (b0 >= 1) ? -3 : 0;
        int c1 = (b1 >= 1) ? -3 : 0;
        int c2 = (b2 >= 1) ? -3 : 0;
        int cur = 7 * e + c0 - 2 * c1 + c2;
        for (int jp = 0; jp < kt; ++jp) {
            res.left_tests++;
            if (cur == 0) return false;
            int nxt = cur + (int)((s0 >> jp) & 1U) - 2 * (int)((s1 >> jp) & 1U) + (int)((s2 >> jp) & 1U);
            if (bt.in_W[base_edge + jp]) {
                res.sign_tests++;
                if ((i64)cur * (i64)nxt <= 0) return false;
            }
            cur = nxt;
        }
        return true;
    };

    for (int t = 1; t <= 29; ++t) {
        for (int i = 0; i < 68; ++i) {
            for (int j = 0; j < 68; ++j) {
                auto [c, k] = euc_div(2 * j - i, 68);
                // Note: 2j - i = 68*c + k => c = (2j - i - k)/68
                for (auto [x, u] : S_r[i]) {
                    int bx = beta_cat(t, x);
                    int mx = std::min(t, x);
                    for (auto [y, v] : S_r[j]) {
                        int by = beta_cat(t, y);
                        int my = std::min(t, y);
                        for (auto [z, w] : S_r[k]) {
                            int bz = beta_cat(t, z);
                            int mz = std::min(t, z);
                            int val = 150 * c + u - 2 * v + w + mx - 2 * my + mz;
                            int rem = (int)mod_pos(val, 45);
                            if (rem > 22) rem -= 45;
                            int e = rem;
                            if (e == 0) {
                                if (i == j) continue;
                                int mn3 = std::min({x, y, z});
                                int mx3 = std::max({x, y, z});
                                if (!(mn3 < t && t < mx3)) continue;
                            } else if (e == 1 || e == -1) {
                                if (t == 15) continue;
                            } else {
                                continue;
                            }
                            if (is_rec_case(t, i) || is_rec_case(t, j) || is_rec_case(t, k)) {
                                res.fail_reason = "retained digit calls recursive case (2.3)";
                                return res;
                            }
                            int idx0 = bt.pair_to_idx[t][bx][i];
                            int idx1 = bt.pair_to_idx[t][by][j];
                            int idx2 = bt.pair_to_idx[t][bz][k];
                            if (idx0 < 0 || idx1 < 0 || idx2 < 0) {
                                res.fail_reason = "missing direct entry in local loop";
                                return res;
                            }
                            for (int p0 = 0; p0 < 2; ++p0) {
                                const auto& ent0 = p0 ? bt.odd_entry[t][idx0] : bt.ordinary[t][idx0];
                                for (int p1 = 0; p1 < 2; ++p1) {
                                    const auto& ent1 = p1 ? bt.odd_entry[t][idx1] : bt.ordinary[t][idx1];
                                    for (int p2 = 0; p2 < 2; ++p2) {
                                        if (e == 0 && i == k && p0 == p2) continue;
                                        const auto& ent2 = p2 ? bt.odd_entry[t][idx2] : bt.ordinary[t][idx2];
                                        if (!test_triple(t, e, bx, by, bz, ent0.D, ent1.D, ent2.D)) {
                                            res.fail_reason = "direct local test failed at stage " + std::to_string(t);
                                            return res;
                                        }
                                        if (e == 0) {
                                            if (!test_triple(15, 0, bx, by, bz, ent0.E, ent1.E, ent2.E)) {
                                                res.fail_reason = "second-string test failed from stage " + std::to_string(t);
                                                return res;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    res.ok = (res.triples == 704880 && res.left_tests == 10014992 && res.sign_tests == 1760576);
    if (!res.ok) res.fail_reason = "Appendix A.4 counts mismatch";
    return res;
}

// ============================================================================
// Template, Slots, Variants, and Raw Word X (Section 2.2 & Section 3)
// ============================================================================

struct RawData {
    static constexpr int M = 1188;
    static constexpr int N = 153252;
    std::vector<uint8_t> tile_seq;   // length M, values 0..5
    std::vector<uint8_t> tmpl;       // length N, values 0..3
    std::array<int, 394> slot_start{};
    std::array<int, 394> slot_type{};
    std::array<std::vector<uint8_t>, 14> var_low;
    std::array<std::vector<uint8_t>, 14> var_high;
    std::vector<uint8_t> row_low;    // length N
    std::vector<uint8_t> row_high;   // length N
    std::vector<int> B0, C0, D0, D1; // prefix counts of length N+1
    std::array<int, M + 1> U_B{}, U_C{};
    std::array<std::array<int, 130>, 6> V_B{}, V_C{};
    bool ok = true;
    std::string err;
};

RawData build_raw_data() {
    RawData rd;
    // Apply h_6 three times to SEED_STR
    static const std::array<std::string, 6> h6 = {"ace", "adf", "bdf", "bdc", "afe", "bce"};
    std::string s = SEED_STR;
    for (int it = 0; it < 3; ++it) {
        std::string nxt;
        nxt.reserve(s.size() * 3);
        for (char c : s) nxt += h6[c - 'a'];
        s = std::move(nxt);
    }
    if ((int)s.size() != RawData::M) { rd.ok = false; rd.err = "M != 1188"; return rd; }
    rd.tile_seq.resize(RawData::M);
    rd.tmpl.resize(RawData::N);
    for (int I = 0; I < RawData::M; ++I) {
        int a = s[I] - 'a';
        rd.tile_seq[I] = (uint8_t)a;
        if (TILE_IMAGES[a].size() != 129) { rd.ok = false; rd.err = "tile image len != 129"; return rd; }
        for (int i = 0; i < 129; ++i) rd.tmpl[129 * I + i] = (uint8_t)(TILE_IMAGES[a][i] - '0');
    }

    // Precompute U_I and V_A
    for (int a = 0; a < 6; ++a) {
        rd.V_B[a][0] = rd.V_C[a][0] = 0;
        for (int i = 0; i < 129; ++i) {
            int sym = TILE_IMAGES[a][i] - '0';
            rd.V_B[a][i + 1] = rd.V_B[a][i] + (sym == 1);
            rd.V_C[a][i + 1] = rd.V_C[a][i] + (sym == 3);
        }
    }
    rd.U_B[0] = rd.U_C[0] = 0;
    for (int I = 0; I < RawData::M; ++I) {
        int a = rd.tile_seq[I];
        rd.U_B[I + 1] = rd.U_B[I] + rd.V_B[a][129];
        rd.U_C[I + 1] = rd.U_C[I] + rd.V_C[a][129];
    }

    // Parse 14 variants
    for (int t = 0; t < 14; ++t) {
        const auto& rv = VARIANTS_RAW[t];
        int m = rv.len;
        int ncd = (m + 2) / 3;
        if (rv.type != t || (int)rv.data.size() != 2 * ncd) {
            rd.ok = false; rd.err = "variant length mismatch at " + std::to_string(t); return rd;
        }
        auto decode_half = [&](int offset) -> std::vector<uint8_t> {
            std::vector<uint8_t> out;
            out.reserve(3 * ncd);
            for (int i = 0; i < ncd; ++i) {
                int v = dec64(rv.data[offset + i]);
                if (v < 0) { rd.ok = false; rd.err = "bad variant digit"; return {}; }
                out.push_back((uint8_t)(v & 3));
                out.push_back((uint8_t)((v >> 2) & 3));
                out.push_back((uint8_t)((v >> 4) & 3));
            }
            out.resize(m);
            return out;
        };
        rd.var_low[t] = decode_half(0);
        rd.var_high[t] = decode_half(ncd);
        if (!rd.ok) return rd;
        int c_lo[4] = {0, 0, 0, 0}, c_hi[4] = {0, 0, 0, 0};
        for (int i = 0; i < m; ++i) {
            uint8_t l = rd.var_low[t][i], h = rd.var_high[t][i];
            if ((l == 1) != (h == 1) || (l == 3) != (h == 3)) {
                rd.ok = false; rd.err = "variant 1/3 mismatch at type " + std::to_string(t); return rd;
            }
            c_lo[l]++; c_hi[h]++;
        }
        if (c_hi[2] - c_lo[2] != 11 || c_lo[0] - c_hi[0] != 11) {
            rd.ok = false; rd.err = "variant delta +/-11 mismatch at type " + std::to_string(t); return rd;
        }
    }

    // Parse 394 slot digits
    std::string digits;
    std::istringstream siss(SLOT_DIGITS_RAW);
    std::string line;
    while (std::getline(siss, line)) {
        std::istringstream ls(line);
        std::string addr;
        if (!(ls >> addr)) continue;
        std::string grp;
        while (ls >> grp) digits += grp;
    }
    if (digits.size() != 394) { rd.ok = false; rd.err = "slot digits != 394"; return rd; }
    int b = 0;
    for (int v = 0; v < 394; ++v) {
        int val = dec64(digits[v]);
        if (val < 0) { rd.ok = false; rd.err = "bad slot digit"; return rd; }
        int d = val / 14;
        int j = val % 14;
        b += d;
        rd.slot_start[v] = 387 * b + O_OFF[j];
        rd.slot_type[v] = j;
    }

    // Verify slot placement, gaps, template 1/3 preservation, and build row_low / row_high
    int min_gap = 1e9;
    for (int v = 0; v < 394; ++v) {
        int st = rd.slot_start[v];
        int tp = rd.slot_type[v];
        int ln = (int)rd.var_low[tp].size();
        if (st < 0 || st + ln > RawData::N) { rd.ok = false; rd.err = "slot OOB"; return rd; }
        if (v + 1 < 394) {
            int gap = rd.slot_start[v + 1] - (st + ln);
            if (gap < 0) { rd.ok = false; rd.err = "slots overlap"; return rd; }
            min_gap = std::min(min_gap, gap);
        }
    }
    int left_margin = rd.slot_start[0];
    int right_margin = RawData::N - (rd.slot_start[393] + (int)rd.var_low[rd.slot_type[393]].size());
    if (min_gap != 41 || left_margin < 346 || right_margin < 346) {
        rd.ok = false; rd.err = "slot margin/gap mismatch"; return rd;
    }

    rd.row_low = rd.tmpl;
    rd.row_high = rd.tmpl;
    for (int v = 0; v < 394; ++v) {
        int st = rd.slot_start[v];
        int tp = rd.slot_type[v];
        int ln = (int)rd.var_low[tp].size();
        for (int i = 0; i < ln; ++i) {
            uint8_t tm = rd.tmpl[st + i];
            uint8_t lo = rd.var_low[tp][i];
            uint8_t hi = rd.var_high[tp][i];
            if ((lo == 1) != (tm == 1) || (lo == 3) != (tm == 3) ||
                (hi == 1) != (tm == 1) || (hi == 3) != (tm == 3)) {
                rd.ok = false; rd.err = "slot overwrote 1 or 3"; return rd;
            }
            rd.row_low[st + i] = lo;
            rd.row_high[st + i] = hi;
        }
    }

    // Prefix counts
    rd.B0.assign(RawData::N + 1, 0);
    rd.C0.assign(RawData::N + 1, 0);
    rd.D0.assign(RawData::N + 1, 0);
    rd.D1.assign(RawData::N + 1, 0);
    for (int i = 0; i < RawData::N; ++i) {
        rd.B0[i + 1] = rd.B0[i] + (rd.row_low[i] == 1);
        rd.C0[i + 1] = rd.C0[i] + (rd.row_low[i] == 3);
        rd.D0[i + 1] = rd.D0[i] + (rd.row_low[i] == 2);
        rd.D1[i + 1] = rd.D1[i] + (rd.row_high[i] == 2);
    }
    if (rd.B0[RawData::N] != 30051 || rd.C0[RawData::N] != 41013 || rd.D0[RawData::N] != 38699) {
        rd.ok = false; rd.err = "all-low totals mismatch"; return rd;
    }
    return rd;
}

// ============================================================================
// Check 3: Raw Word Proposition 3.1 (Section 3.1 & 3.2)
// ============================================================================

struct RawPropResult {
    bool ok = false;
    int min_dB = 0, max_dB = 0, min_dC = 0, max_dC = 0;
    int zero_diff_count = 0, zero_diff_min = 0, zero_diff_max = 0;
    i64 third_triples = 0;
    int distinct_inputs = 0;
    bool no_xxx = false;
    std::string err;
};

RawPropResult check_raw_proposition(const RawData& rd, const BitTables& bt) {
    RawPropResult res;
    if (!rd.ok) { res.err = rd.err; return res; }

    // 1. Check no xxx in cyclic row_low and row_high
    res.no_xxx = true;
    for (int i = 0; i < RawData::N; ++i) {
        int i1 = (i + 1) % RawData::N;
        int i2 = (i + 2) % RawData::N;
        if ((rd.row_low[i] == rd.row_low[i1] && rd.row_low[i1] == rd.row_low[i2]) ||
            (rd.row_high[i] == rd.row_high[i1] && rd.row_high[i1] == rd.row_high[i2])) {
            res.no_xxx = false; break;
        }
    }
    if (!res.no_xxx) { res.err = "found xxx in raw row"; return res; }

    // 2. Section 3.1 grid for delta = 0
    struct LocalSummary {
        int min_B = 1e9, max_B = -1e9, min_C = 1e9, max_C = -1e9;
        std::unordered_map<i64, std::vector<int>> L_to_dji; // key = (LB<<16) | (LC & 0xFFFF)
    };
    std::vector<LocalSummary> loc(3 * 216);
    auto loc_idx = [](int s, int a0, int a1, int a2) {
        return (s + 1) * 216 + (a0 * 36 + a1 * 6 + a2);
    };
    auto pack_BC = [](int B, int C) -> i64 {
        return ((i64)B << 20) ^ (i64)(C + 100000);
    };

    for (int a0 = 0; a0 < 6; ++a0) {
        for (int a1 = 0; a1 < 6; ++a1) {
            for (int a2 = 0; a2 < 6; ++a2) {
                for (int i = 0; i < 129; ++i) {
                    int b0 = rd.V_B[a0][i], c0 = rd.V_C[a0][i];
                    for (int j = 0; j < 129; ++j) {
                        auto [s, k] = euc_div(2 * j - i, 129);
                        int LB = b0 - 2 * rd.V_B[a1][j] + rd.V_B[a2][k];
                        int LC = c0 - 2 * rd.V_C[a1][j] + rd.V_C[a2][k];
                        auto& ls = loc[loc_idx(s, a0, a1, a2)];
                        if (LB < ls.min_B) ls.min_B = LB;
                        if (LB > ls.max_B) ls.max_B = LB;
                        if (LC < ls.min_C) ls.min_C = LC;
                        if (LC > ls.max_C) ls.max_C = LC;
                        ls.L_to_dji[pack_BC(LB, LC)].push_back(j - i);
                    }
                }
            }
        }
    }
    for (auto& ls : loc) {
        for (auto& [key, vec] : ls.L_to_dji) {
            std::sort(vec.begin(), vec.end());
            vec.erase(std::unique(vec.begin(), vec.end()), vec.end());
        }
    }

    int mnB = 1e9, mxB = -1e9, mnC = 1e9, mxC = -1e9;
    std::set<int> zero_diffs;
    const int UM_B = rd.U_B[RawData::M];
    const int UM_C = rd.U_C[RawData::M];
    for (int I = 0; I < RawData::M; ++I) {
        int aI = rd.tile_seq[I];
        int UI_B = rd.U_B[I], UI_C = rd.U_C[I];
        for (int Jp = 0; Jp < RawData::M; ++Jp) {
            int aJ = rd.tile_seq[Jp];
            int UJ_B = rd.U_B[Jp], UJ_C = rd.U_C[Jp];
            for (int s = -1; s <= 1; ++s) {
                auto [rho, H] = euc_div(2 * Jp - I + s, RawData::M);
                int aH = rd.tile_seq[H];
                const auto& ls = loc[loc_idx(s, aI, aJ, aH)];
                if (ls.min_B > ls.max_B) continue;
                int BB = UI_B - 2 * UJ_B + rd.U_B[H] + rho * UM_B;
                int BC = UI_C - 2 * UJ_C + rd.U_C[H] + rho * UM_C;
                mnB = std::min(mnB, BB + ls.min_B);
                mxB = std::max(mxB, BB + ls.max_B);
                mnC = std::min(mnC, BC + ls.min_C);
                mxC = std::max(mxC, BC + ls.max_C);
                auto it = ls.L_to_dji.find(pack_BC(-BB, -BC));
                if (it != ls.L_to_dji.end()) {
                    for (int dji : it->second) {
                        int d = (int)mod_pos(129 * (Jp - I) + dji, RawData::N);
                        if (d >= RawData::N / 2) d -= RawData::N;
                        zero_diffs.insert(d);
                    }
                }
            }
        }
    }
    res.min_dB = mnB; res.max_dB = mxB;
    res.min_dC = mnC; res.max_dC = mxC;
    res.zero_diff_count = (int)zero_diffs.size();
    res.zero_diff_min = zero_diffs.empty() ? 0 : *zero_diffs.begin();
    res.zero_diff_max = zero_diffs.empty() ? 0 : *zero_diffs.rbegin();

    if (mnB != -429 || mxB != 421 || mnC != -338 || mxC != 327) {
        res.err = "Delta B / Delta C bounds mismatch"; return res;
    }
    if (res.zero_diff_count != 279 || res.zero_diff_min != -173 || res.zero_diff_max != 173) {
        res.err = "zero-difference offset set mismatch"; return res;
    }

    // 3. Section 3.2: extended counts on [-346, N+345] and third-count test
    constexpr int OFF = 346;
    constexpr int EXT_LEN = RawData::N + 2 * OFF; // covers [-346, N+345]
    std::vector<int> eB0(EXT_LEN), eC0(EXT_LEN), eD0(EXT_LEN), v_of(EXT_LEN), g_of(EXT_LEN);
    std::array<int, 393> mids{};
    for (int v = 0; v < 393; ++v) {
        int end_v = rd.slot_start[v] + (int)rd.var_low[rd.slot_type[v]].size();
        mids[v] = (end_v + rd.slot_start[v + 1]) / 2;
    }
    int cur_v = 0;
    for (int p = -OFF; p < RawData::N + OFF; ++p) {
        int idx = p + OFF;
        if (p < 0) {
            eB0[idx] = rd.B0[p + RawData::N] - rd.B0[RawData::N];
            eC0[idx] = rd.C0[p + RawData::N] - rd.C0[RawData::N];
            eD0[idx] = rd.D0[p + RawData::N] - rd.D0[RawData::N];
        } else if (p > RawData::N) {
            eB0[idx] = rd.B0[p - RawData::N] + rd.B0[RawData::N];
            eC0[idx] = rd.C0[p - RawData::N] + rd.C0[RawData::N];
            eD0[idx] = rd.D0[p - RawData::N] + rd.D0[RawData::N];
        } else {
            eB0[idx] = rd.B0[p];
            eC0[idx] = rd.C0[p];
            eD0[idx] = rd.D0[p];
        }
        while (cur_v < 393 && p >= mids[cur_v]) cur_v++;
        v_of[idx] = cur_v;
        int cp = std::max(0, std::min(p, RawData::N));
        g_of[idx] = (rd.D1[cp] - rd.D0[cp]) - 11 * cur_v;
    }

    using Input8 = std::array<int, 8>;
    std::set<Input8> uniq_inputs;
    for (int l = 0; l <= 173; ++l) {
        for (int x = -OFF; x < RawData::N; ++x) {
            int ix = x + OFF, iy = x + l + OFF, iz = x + 2 * l + OFF;
            if (eB0[ix] - 2 * eB0[iy] + eB0[iz] != 0) continue;
            if (eC0[ix] - 2 * eC0[iy] + eC0[iz] != 0) continue;
            res.third_triples++;
            int v = v_of[iy];
            int dx = v_of[ix] - v;
            int dz = v_of[iz] - v;
            if (std::abs(dx) > 1 || std::abs(dz) > 1) {
                res.err = "|d_p| > 1 in Section 3.2"; return res;
            }
            int dD0 = eD0[ix] - 2 * eD0[iy] + eD0[iz];
            uniq_inputs.insert({dx, dz, g_of[ix], g_of[iy], g_of[iz], dD0, bt.in_W[v] ? 1 : 0, l >= 2 ? 1 : 0});
        }
    }
    res.distinct_inputs = (int)uniq_inputs.size();
    if (res.third_triples != 411445 || res.distinct_inputs != 2021) {
        res.err = "Section 3.2 counts mismatch"; return res;
    }

    auto R_corr = [](int dp, int gp, int b, int e) -> int {
        if (dp == -1) return (gp - 11) * e;
        if (dp == 0)  return gp * b;
        return 11 * b + gp * e;
    };
    for (const auto& inp : uniq_inputs) {
        int dx = inp[0], dz = inp[1], gx = inp[2], gy = inp[3], gz = inp[4];
        int dD0 = inp[5], inW = inp[6], lge2 = inp[7];
        for (int mask = 0; mask < 32; ++mask) {
            int i = (mask >> 0) & 1, j = (mask >> 1) & 1, k = (mask >> 2) & 1;
            int r = (mask >> 3) & 1, s = (mask >> 4) & 1;
            int m = dD0 + R_corr(dx, gx, i, r) - 2 * gy * j + R_corr(dz, gz, k, s);
            int eps = i - 2 * j + k;
            if (lge2 && i == j && j == k && m == 0) {
                res.err = "Section 3.2 implication 1 failed"; return res;
            }
            if ((m % 11 == 0) && m != 0 && m != 11 * eps) {
                if (!inW || (i64)(-m) * (i64)(11 * eps - m) >= 0) {
                    res.err = "Section 3.2 implication 2 failed"; return res;
                }
            }
        }
    }
    res.ok = true;
    return res;
}

// ============================================================================
// Repair Layers J and K (Section 2.4 & Section 4)
// ============================================================================

struct CutRec {
    int x, d, w, a;
    Vec4 Q;       // Parikh of T_R(x,d)[0..a)
    Vec4 E;       // Q - (a/L) * A * e_x
    int sig_letter;
    int sig_state; // 0=singleton, 1=left, 2=right
    int eta;       // role for J input (0..27), -1 for K
};

struct RepairLayer {
    int L;
    Vec4 A_col0;
    Vec4 B_row0;
    i64 D_star;
    std::vector<int> allowed_d;
    std::array<std::array<std::vector<uint8_t>, 4>, 4> tiles; // [x][d]
    std::vector<CutRec> cuts;
    bool ok = true;
    std::string err;
};

RepairLayer build_layer(bool is_K) {
    RepairLayer rl;
    if (!is_K) {
        rl.L = 27;
        rl.A_col0 = {7, 11, 4, 5};
        rl.B_row0 = {-1, 17, -10, -1};
        rl.D_star = 135;
        rl.allowed_d = {0, 1, 2, 3};
    } else {
        rl.L = 114;
        rl.A_col0 = {22, 34, 31, 27};
        rl.B_row0 = {-7549, 7157, 659, 773};
        rl.D_star = 118560;
        rl.allowed_d = {0, 3};
    }

    // Check B* A = D* I_4
    for (int c = 0; c < 4; ++c) {
        Vec4 ec = {0, 0, 0, 0}; ec[c] = 1;
        Vec4 prod = circ_mat_mul_row(rl.B_row0, circ_mat_mul_col(rl.A_col0, ec));
        for (int r = 0; r < 4; ++r) {
            if (prod[r] != (r == c ? rl.D_star : 0)) {
                rl.ok = false; rl.err = "B* A != D* I"; return rl;
            }
        }
    }

    const std::string& base = is_K ? K_BASE : J_BASE;
    if ((int)base.size() != rl.L) { rl.ok = false; rl.err = "base len mismatch"; return rl; }

    auto get_patch = [&](int d) -> std::string {
        if (!is_K) {
            if (d == 1) return J_P1;
            if (d == 2) return J_P2;
            return J_P3;
        }
        return K_P3;
    };

    for (int x = 0; x < 4; ++x) {
        for (int d : rl.allowed_d) {
            int w = (d == 0) ? 1 : 2;
            std::string raw;
            if (d == 0) {
                raw = base;
            } else {
                std::string p = get_patch(d);
                int m = (int)p.size() / 2;
                raw = base.substr(0, rl.L - m) + p + base.substr(m);
            }
            if ((int)raw.size() != w * rl.L) { rl.ok = false; rl.err = "tile len mismatch"; return rl; }
            auto& tv = rl.tiles[x][d];
            tv.resize(w * rl.L);
            Vec4 par = {0, 0, 0, 0};
            for (int i = 0; i < w * rl.L; ++i) {
                tv[i] = (uint8_t)(((raw[i] - '0') + x) & 3);
                par[tv[i]]++;
            }
            // Check Parikh vector == w * A * e_x
            Vec4 ex = {0, 0, 0, 0}; ex[x] = 1;
            Vec4 Aex = circ_mat_mul_col(rl.A_col0, ex);
            for (int r = 0; r < 4; ++r) {
                if (par[r] != w * Aex[r]) { rl.ok = false; rl.err = "tile Parikh mismatch"; return rl; }
            }
            // Check starts and ends with x
            if (tv.front() != x || tv.back() != x) {
                rl.ok = false; rl.err = "tile does not begin/end with x"; return rl;
            }
            // Build cuts
            Vec4 Q = {0, 0, 0, 0};
            for (int a = 0; a < w * rl.L; ++a) {
                CutRec cr;
                cr.x = x; cr.d = d; cr.w = w; cr.a = a;
                cr.Q = Q;
                int half = a / rl.L;
                for (int r = 0; r < 4; ++r) cr.E[r] = Q[r] - half * Aex[r];
                if (is_K) {
                    cr.sig_letter = x;
                    cr.sig_state = (d == 0) ? 0 : (half == 0 ? 1 : 2);
                    cr.eta = -1;
                } else {
                    int y = tv[a];
                    bool eq_l = (a > 0 && tv[a - 1] == y);
                    bool eq_r = (a + 1 < w * rl.L && tv[a + 1] == y);
                    if (eq_l && eq_r) { rl.ok = false; rl.err = "yyy in J tile"; return rl; }
                    cr.sig_letter = y;
                    cr.sig_state = eq_r ? 1 : (eq_l ? 2 : 0);
                    cr.eta = x + 4 * (d + 3 * half);
                }
                rl.cuts.push_back(cr);
                Q[tv[a]]++;
            }
        }
    }
    return rl;
}

// ============================================================================
// Check 4: Eliminating the Origin (Section 4.2, Lemma 4.1, Table 4.1)
// ============================================================================

struct RebaseResult {
    bool ok = false;
    int equal_pairs = 0;
    int cuts = 0, keys = 0, key_triples = 0;
    i64 cut_triples = 0, failed_triples = 0;
    std::string err;
};

RebaseResult check_rebasing(const RepairLayer& rl, bool is_K) {
    RebaseResult res;
    if (!rl.ok) { res.err = rl.err; return res; }

    // Scan adjacent equal pairs inside all tiles
    for (int x = 0; x < 4; ++x) {
        for (int d : rl.allowed_d) {
            const auto& tv = rl.tiles[x][d];
            for (size_t i = 0; i + 1 < tv.size(); ++i) {
                if (tv[i] == tv[i + 1]) {
                    res.equal_pairs++;
                    if (is_K) { res.err = "equal pair inside K tile"; return res; }
                    if (i + 2 >= tv.size() || tv[i + 2] != ((tv[i] + 3) & 3)) {
                        res.err = "J equal pair not followed by x-1"; return res;
                    }
                }
            }
        }
    }
    if ((!is_K && res.equal_pairs != 180) || (is_K && res.equal_pairs != 0)) {
        res.err = "equal pairs count mismatch"; return res;
    }

    // Precompute A * e_x
    Vec4 Aex[4];
    for (int x = 0; x < 4; ++x) {
        Vec4 ex = {0, 0, 0, 0}; ex[x] = 1;
        Aex[x] = circ_mat_mul_col(rl.A_col0, ex);
    }

    // Group cuts by B* Q(a) mod D*
    std::unordered_map<Vec4, std::vector<const CutRec*>, Vec4Hash> groups;
    for (const auto& c : rl.cuts) {
        Vec4 key = mod4_vec(circ_mat_mul_row(rl.B_row0, c.Q), rl.D_star);
        groups[key].push_back(&c);
    }
    res.cuts = (int)rl.cuts.size();
    res.keys = (int)groups.size();

    for (const auto& [k0, g0] : groups) {
        for (const auto& [k1, g1] : groups) {
            Vec4 k2 = mod4_vec({2*k1[0]-k0[0], 2*k1[1]-k0[1], 2*k1[2]-k0[2], 2*k1[3]-k0[3]}, rl.D_star);
            auto it2 = groups.find(k2);
            if (it2 == groups.end()) continue;
            res.key_triples++;
            const auto& g2 = it2->second;
            for (const CutRec* c0 : g0) {
                for (const CutRec* c1 : g1) {
                    for (const CutRec* c2 : g2) {
                        res.cut_triples++;
                        bool found = false;
                        for (int i0 = 0; i0 <= c0->w && !found; ++i0) {
                            Vec4 v0;
                            for (int r = 0; r < 4; ++r) v0[r] = c0->Q[r] - i0 * Aex[c0->x][r];
                            for (int i1 = 0; i1 <= c1->w && !found; ++i1) {
                                Vec4 v1;
                                for (int r = 0; r < 4; ++r) v1[r] = c1->Q[r] - i1 * Aex[c1->x][r];
                                for (int i2 = 0; i2 <= c2->w && !found; ++i2) {
                                    bool eq0 = true;
                                    for (int r = 0; r < 4; ++r) {
                                        i64 v2r = c2->Q[r] - i2 * Aex[c2->x][r];
                                        if (v0[r] - 2 * v1[r] + v2r != 0) { eq0 = false; break; }
                                    }
                                    if (!eq0) continue;
                                    // Require each g in {-1, 0, 1} fails at least one test
                                    bool rules_out_all = true;
                                    i64 tv_diff = tot4(v1) - tot4(v0);
                                    const CutRec* cs[3] = {c0, c1, c2};
                                    int is[3] = {i0, i1, i2};
                                    for (int g = -1; g <= 1; ++g) {
                                        bool g_ok = true;
                                        if (rl.L * g + tv_diff < 2) g_ok = false;
                                        if (g_ok && g != 0 && !(c1->w == 2 && i1 == 1)) g_ok = false;
                                        if (g_ok) {
                                            for (int j = 0; j < 2; ++j) {
                                                int b = g + is[j] - is[j + 1];
                                                if (b == 0) {
                                                    if (cs[j]->x != cs[j + 1]->x || cs[j]->d != cs[j + 1]->d) {
                                                        g_ok = false; break;
                                                    }
                                                } else {
                                                    if (b < cs[j]->w) { g_ok = false; break; }
                                                    if (b == cs[j]->w) {
                                                        if (cs[j]->x == cs[j + 1]->x) { g_ok = false; break; }
                                                        if (cs[j]->w == 2 && ((cs[j]->x + cs[j]->d) & 3) != cs[j + 1]->x) {
                                                            g_ok = false; break;
                                                        }
                                                        if (cs[j + 1]->w == 2 && ((cs[j + 1]->x + cs[j + 1]->d) & 3) == cs[j]->x) {
                                                            g_ok = false; break;
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        if (g_ok) { rules_out_all = false; break; }
                                    }
                                    if (rules_out_all) found = true;
                                }
                            }
                        }
                        if (!found) res.failed_triples++;
                    }
                }
            }
        }
    }

    if (!is_K) {
        res.ok = (res.cuts == 756 && res.keys == 207 && res.key_triples == 2003 &&
                  res.cut_triples == 92184 && res.failed_triples == 0);
    } else {
        res.ok = (res.cuts == 1368 && res.keys == 596 && res.key_triples == 3150 &&
                  res.cut_triples == 32484 && res.failed_triples == 0);
    }
    if (!res.ok) res.err = "Table 4.1 counts/rebasing mismatch";
    return res;
}

// ============================================================================
// Check 5: Lattice Bounds and Eight Nonzero Candidates (Section 5)
// ============================================================================

struct LatticeResult {
    bool ok = false;
    std::vector<Vec4> candidates;
    std::string err;
};

LatticeResult check_lattice(const RepairLayer& J, const RepairLayer& K) {
    LatticeResult res;
    const Vec4 f1 = {0, 59, -88, 243};
    const Vec4 f2 = {0, 331, 88, 147};
    auto make_fbar = [](const Vec4& f) -> Vec4 {
        i64 s = tot4(f);
        return {4*f[0]-s, 4*f[1]-s, 4*f[2]-s, 4*f[3]-s};
    };
    const Vec4 fb[2] = {make_fbar(f1), make_fbar(f2)};
    const int b_idx[2] = {1, 3};

    // Check fbar * A_K * A_J = 15600 * (4 e_b^T - 1^T)
    for (int k = 0; k < 2; ++k) {
        for (int c = 0; c < 4; ++c) {
            Vec4 ec = {0, 0, 0, 0}; ec[c] = 1;
            Vec4 v = circ_mat_mul_col(K.A_col0, circ_mat_mul_col(J.A_col0, ec));
            i64 val = 0;
            for (int r = 0; r < 4; ++r) val += fb[k][r] * v[r];
            i64 exp = 15600LL * ((c == b_idx[k] ? 4 : 0) - 1);
            if (val != exp) { res.err = "fbar A_K A_J identity failed"; return res; }
        }
        // Check bounds on fbar A_K E_J and fbar E_K
        i64 mnJ = 1e18, mxJ = -1e18, mnK = 1e18, mxK = -1e18;
        for (const auto& cj : J.cuts) {
            Vec4 v = circ_mat_mul_col(K.A_col0, cj.E);
            i64 val = 0;
            for (int r = 0; r < 4; ++r) val += fb[k][r] * v[r];
            mnJ = std::min(mnJ, val); mxJ = std::max(mxJ, val);
        }
        for (const auto& ck : K.cuts) {
            i64 val = 0;
            for (int r = 0; r < 4; ++r) val += fb[k][r] * ck.E[r];
            mnK = std::min(mnK, val); mxK = std::max(mxK, val);
        }
        if (mnJ != -35360 || mxJ != 58240 || mnK != -5980 || mxK != 8060) {
            res.err = "error bounds in Lemma 5.1 mismatch"; return res;
        }
    }

    i64 extra = (3LL * 15600 + 2LL * (66300 + 41340)) / 4;
    i64 B1 = 15600LL * 429 + extra;
    i64 B2 = 15600LL * 338 + extra;
    if (extra != 65520 || B1 != 6757920 || B2 != 5338320) {
        res.err = "Lemma 5.1 final bounds mismatch"; return res;
    }

    // Lattice plane w . z = 0
    const Vec4 lam = {341747, 1, 241774791, 241702884};
    const Vec3 w = {lam[1] - lam[0], lam[2] - lam[0], lam[3] - lam[0]};
    const Vec3 U = {-749, -16986, 16990};
    const Vec3 V = {14419, 4753, -4734};
    const Vec3 d = {-45586890, 0, -64547};

    // U x V == w
    Vec3 uxv = {
        U[1]*V[2] - U[2]*V[1],
        U[2]*V[0] - U[0]*V[2],
        U[0]*V[1] - U[1]*V[0]
    };
    if (uxv != w) { res.err = "U x V != w"; return res; }
    i128 wdotd = (i128)w[0]*d[0] + (i128)w[1]*d[1] + (i128)w[2]*d[2];
    if (wdotd != 1) { res.err = "w . d != 1"; return res; }

    auto dot3 = [](const Vec3& a, const Vec3& b) -> i64 {
        return a[0]*b[0] + a[1]*b[1] + a[2]*b[2];
    };
    const Vec3 r1 = {59, -88, 243}, r2 = {331, 88, 147};
    i64 m00 = dot3(r1, U), m01 = dot3(r1, V);
    i64 m10 = dot3(r2, U), m11 = dot3(r2, V);
    i128 D0p = (i128)m00 * m11 - (i128)m01 * m10;
    if (m00 != 5579147 || m01 != -717905 || m10 != 754843 || m11 != 4495055 ||
        D0p != (i128)25620478182000LL) {
        res.err = "observation matrix/det mismatch"; return res;
    }

    i128 bound_m = (i128)std::abs(m11) * B1 + (i128)std::abs(m01) * B2;
    i128 bound_n = (i128)std::abs(m10) * B1 + (i128)std::abs(m00) * B2;
    if (bound_m != (i128)34209628705200LL || bound_n != (i128)34884440619600LL ||
        bound_m >= 2 * D0p || bound_n >= 2 * D0p) {
        res.err = "Cramer bounds mismatch"; return res;
    }

    int count9 = 0;
    for (int m = -1; m <= 1; ++m) {
        for (int n = -1; n <= 1; ++n) {
            i64 v1 = m00 * m + m01 * n;
            i64 v2 = m10 * m + m11 * n;
            if (std::abs(v1) <= B1 && std::abs(v2) <= B2) {
                count9++;
                if (m != 0 || n != 0) {
                    Vec3 z = {m*U[0] + n*V[0], m*U[1] + n*V[1], m*U[2] + n*V[2]};
                    Vec4 z4 = {-(z[0]+z[1]+z[2]), z[0], z[1], z[2]};
                    i128 ldot = (i128)lam[0]*z4[0] + (i128)lam[1]*z4[1] +
                                (i128)lam[2]*z4[2] + (i128)lam[3]*z4[3];
                    if (ldot != 0 || tot4(z4) != 0) { res.err = "candidate not in kernel"; return res; }
                    res.candidates.push_back(z4);
                }
            }
        }
    }
    if (count9 != 9 || res.candidates.size() != 8) {
        res.err = "expected 9 lattice points / 8 nonzero candidates"; return res;
    }

    // Check affine class identity in Appendix B
    if (45651437LL * 341746LL - 64547LL * 241702883LL != 1LL) {
        res.err = "Appendix B Bezout identity failed"; return res;
    }
    res.ok = true;
    return res;
}

// ============================================================================
// Check 6 & 7: Inverse Catalogue R and Forward Exclusion F (Sections 6 & 7)
// ============================================================================

struct InverseContext {
    std::vector<Vec4> K_errors;               // 607 sorted lexicographically
    std::vector<int> K_err_to_map;            // index 0..24
    // Map structure: list of (E_J, bitmask of roles 0..27)
    struct MapEntry { Vec4 f; uint32_t role_mask; };
    std::vector<std::vector<MapEntry>> maps;  // 25 distinct maps
    // Buckets for K_errors by B*_K e mod D*_K
    std::unordered_map<Vec4, std::vector<int>, Vec4Hash> K_buckets;
    // Buckets for each map m by B*_J f mod D*_J
    std::vector<std::unordered_map<Vec4, std::vector<int>, Vec4Hash>> J_buckets;
    bool ok = true;
    std::string err;
};

InverseContext build_inverse_context(const RepairLayer& J, const RepairLayer& K) {
    InverseContext ctx;
    // Group J cuts by signature (letter*3 + state) -> map(E_J -> role_mask)
    std::array<std::map<Vec4, uint32_t>, 12> J_by_sig;
    for (const auto& cj : J.cuts) {
        int sig = cj.sig_letter * 3 + cj.sig_state;
        J_by_sig[sig][cj.E] |= (1U << cj.eta);
    }

    // Group K cuts by E_K in lexicographic order
    std::map<Vec4, uint32_t> K_sigs;
    for (const auto& ck : K.cuts) {
        int sig = ck.sig_letter * 3 + ck.sig_state;
        K_sigs[ck.E] |= (1U << sig);
    }
    if (K_sigs.size() != 607) { ctx.ok = false; ctx.err = "K errors != 607"; return ctx; }

    std::map<std::vector<std::pair<Vec4, uint32_t>>, int> map_dedup;
    ctx.K_errors.reserve(K_sigs.size());
    ctx.K_err_to_map.reserve(K_sigs.size());

    for (const auto& [e, sig_mask] : K_sigs) {
        int e_id = (int)ctx.K_errors.size();
        ctx.K_errors.push_back(e);
        Vec4 kr = mod4_vec(circ_mat_mul_row(K.B_row0, e), K.D_star);
        ctx.K_buckets[kr].push_back(e_id);

        std::map<Vec4, uint32_t> M_e;
        for (int sig = 0; sig < 12; ++sig) {
            if (!((sig_mask >> sig) & 1U)) continue;
            for (const auto& [f, rmask] : J_by_sig[sig]) {
                M_e[f] |= rmask;
            }
        }
        std::vector<std::pair<Vec4, uint32_t>> canonical(M_e.begin(), M_e.end());
        auto [it, ins] = map_dedup.emplace(canonical, (int)ctx.maps.size());
        if (ins) {
            std::vector<InverseContext::MapEntry> entries;
            entries.reserve(canonical.size());
            std::unordered_map<Vec4, std::vector<int>, Vec4Hash> jb;
            for (const auto& [f, rmask] : canonical) {
                int fid = (int)entries.size();
                entries.push_back({f, rmask});
                Vec4 jr = mod4_vec(circ_mat_mul_row(J.B_row0, f), J.D_star);
                jb[jr].push_back(fid);
            }
            ctx.maps.push_back(std::move(entries));
            ctx.J_buckets.push_back(std::move(jb));
        }
        ctx.K_err_to_map.push_back(it->second);
    }
    if (ctx.maps.size() != 25) { ctx.ok = false; ctx.err = "distinct maps != 25"; return ctx; }
    return ctx;
}

// Forward observation table O(p) for all 0 <= p < N
struct ObsPair { uint8_t d; uint8_t eta; };
struct ObsSet {
    int count = 0;
    ObsPair p[2];
};

std::vector<ObsSet> build_forward_obs(const RawData& rd) {
    std::vector<ObsSet> O(RawData::N);
    auto get_role = [](const std::vector<uint8_t>& row, int p) -> uint8_t {
        int s_m1 = row[(p - 1 + RawData::N) % RawData::N];
        int s_0  = row[p];
        int s_1  = row[(p + 1) % RawData::N];
        int s_2  = row[(p + 2) % RawData::N];
        int d = 0, ell = 0;
        if (s_0 == s_m1) {
            ell = 1;
            d = (s_1 - s_0 + 4) & 3;
        } else if (s_0 == s_1) {
            ell = 0;
            d = (s_2 - s_0 + 4) & 3;
        } else {
            ell = 0;
            d = 0;
        }
        return (uint8_t)(s_0 + 4 * (d + 3 * ell));
    };
    for (int p = 0; p < RawData::N; ++p) {
        ObsPair a = {(uint8_t)(rd.D0[p] % 11), get_role(rd.row_low, p)};
        ObsPair b = {(uint8_t)(rd.D1[p] % 11), get_role(rd.row_high, p)};
        O[p].p[0] = a;
        if (a.d == b.d && a.eta == b.eta) {
            O[p].count = 1;
        } else {
            O[p].p[1] = b;
            O[p].count = 2;
        }
    }
    return O;
}

// Precomputed local buckets for forward scan across delta in {-1, 0, 1}
struct ForwardLocalData {
    struct TripleIJK { uint8_t i, j, k; };
    struct Bucket {
        int min_B = 1e9, max_B = -1e9, min_C = 1e9, max_C = -1e9;
        std::unordered_map<i64, std::vector<TripleIJK>> map_L;
    };
    std::array<std::vector<Bucket>, 3> buckets; // [delta+1][(s+1)*216 + a0*36+a1*6+a2]
    std::array<int, 3> global_min_B, global_max_B;

    static inline i64 pack_L(int B, int C) {
        return ((i64)B << 20) ^ (i64)(C + 100000);
    }
    static inline int bidx(int s, int a0, int a1, int a2) {
        return (s + 1) * 216 + (a0 * 36 + a1 * 6 + a2);
    }

    void init(const RawData& rd) {
        for (int di = 0; di < 3; ++di) {
            int delta = di - 1;
            buckets[di].assign(3 * 216, Bucket{});
            int gmnB = 1e9, gmxB = -1e9;
            for (int a0 = 0; a0 < 6; ++a0) {
                for (int a1 = 0; a1 < 6; ++a1) {
                    for (int a2 = 0; a2 < 6; ++a2) {
                        for (int i = 0; i < 129; ++i) {
                            int b0 = rd.V_B[a0][i], c0 = rd.V_C[a0][i];
                            for (int j = 0; j < 129; ++j) {
                                auto [s, k] = euc_div(2 * j - i + delta, 129);
                                int LB = b0 - 2 * rd.V_B[a1][j] + rd.V_B[a2][k];
                                int LC = c0 - 2 * rd.V_C[a1][j] + rd.V_C[a2][k];
                                auto& bk = buckets[di][bidx(s, a0, a1, a2)];
                                if (LB < bk.min_B) bk.min_B = LB;
                                if (LB > bk.max_B) bk.max_B = LB;
                                if (LC < bk.min_C) bk.min_C = LC;
                                if (LC > bk.max_C) bk.max_C = LC;
                                if (LB < gmnB) gmnB = LB;
                                if (LB > gmxB) gmxB = LB;
                                bk.map_L[pack_L(LB, LC)].push_back({(uint8_t)i, (uint8_t)j, (uint8_t)k});
                            }
                        }
                    }
                }
            }
            global_min_B[di] = gmnB;
            global_max_B[di] = gmxB;
        }
    }
};

struct ExclusionResult {
    i64 ordered_K_lifts = 0;
    i64 distinct_middle = 0;
    i64 J_role_products = 0;
    i64 R_keys = 0;
    std::array<int, 3> R_keys_by_delta = {0, 0, 0};
    i64 R_bits = 0;
    i64 S_size = 0;
    i64 F_grids_hit = 0;
    i64 F_offset_triples = 0;
    i64 F_joint_obs = 0;
    i64 F_keys = 0;
    i64 F_bits = 0;
    i64 shared_keys = 0;
    i64 intersection_bits = 0;
    // Example checks from Sections 6.3 & 7.2
    int ex_R_bits = -1;
    bool ex_bit_2387 = false;
    int ex_F_bits = -1;
    bool ex_F_exact_two = false;
    bool exact_div_ok = true;
};

ExclusionResult run_inverse_and_forward_exclusion(
    const std::vector<Vec4>& targets,
    const RepairLayer& J,
    const RepairLayer& K,
    const InverseContext& ctx,
    const RawData& rd,
    const std::vector<ObsSet>& O,
    const ForwardLocalData& fld)
{
    ExclusionResult res;

    // 1. Inverse lift through K
    struct MidRec {
        Vec4 p;
        int m0, m1, m2;
        bool operator==(const MidRec& o) const {
            return p == o.p && m0 == o.m0 && m1 == o.m1 && m2 == o.m2;
        }
    };
    struct MidRecHash {
        size_t operator()(const MidRec& r) const noexcept {
            u64 h = Vec4Hash{}(r.p);
            h = h * 1315423911ULL ^ (u64)(r.m0 * 625 + r.m1 * 25 + r.m2);
            return (size_t)h;
        }
    };
    std::unordered_map<MidRec, bool, MidRecHash> mid_set;

    const int nK = (int)ctx.K_errors.size();
    for (const Vec4& z : targets) {
        for (int i0 = 0; i0 < nK; ++i0) {
            const Vec4& e0 = ctx.K_errors[i0];
            int m0 = ctx.K_err_to_map[i0];
            for (int i1 = 0; i1 < nK; ++i1) {
                const Vec4& e1 = ctx.K_errors[i1];
                Vec4 rhs = {z[0]-e0[0]+2*e1[0], z[1]-e0[1]+2*e1[1],
                            z[2]-e0[2]+2*e1[2], z[3]-e0[3]+2*e1[3]};
                Vec4 num_rhs = circ_mat_mul_row(K.B_row0, rhs);
                Vec4 kr = mod4_vec(num_rhs, K.D_star);
                auto it = ctx.K_buckets.find(kr);
                if (it == ctx.K_buckets.end()) continue;
                int m1 = ctx.K_err_to_map[i1];
                for (int i2 : it->second) {
                    res.ordered_K_lifts++;
                    const Vec4& e2 = ctx.K_errors[i2];
                    Vec4 diff_v = sub4(rhs, e2);
                    Vec4 num = circ_mat_mul_row(K.B_row0, diff_v);
                    Vec4 p;
                    for (int c = 0; c < 4; ++c) {
                        if (num[c] % K.D_star != 0) res.exact_div_ok = false;
                        p[c] = num[c] / K.D_star;
                    }
                    int a = m0, b = ctx.K_err_to_map[i2];
                    if (a > b) std::swap(a, b);
                    mid_set.emplace(MidRec{p, a, m1, b}, true);
                }
            }
        }
    }
    res.distinct_middle = (i64)mid_set.size();

    // 2. Inverse lift through J
    std::unordered_map<Key4, RoleBits, Key4Hash> R;
    for (const auto& [mr, _] : mid_set) {
        const auto& M0 = ctx.maps[mr.m0];
        const auto& M1 = ctx.maps[mr.m1];
        const auto& M2 = ctx.maps[mr.m2];
        const auto& jb2 = ctx.J_buckets[mr.m2];
        for (const auto& e0 : M0) {
            for (const auto& e1 : M1) {
                Vec4 rhs = {mr.p[0]-e0.f[0]+2*e1.f[0], mr.p[1]-e0.f[1]+2*e1.f[1],
                            mr.p[2]-e0.f[2]+2*e1.f[2], mr.p[3]-e0.f[3]+2*e1.f[3]};
                Vec4 num_rhs = circ_mat_mul_row(J.B_row0, rhs);
                Vec4 jr = mod4_vec(num_rhs, J.D_star);
                auto it = jb2.find(jr);
                if (it == jb2.end()) continue;
                for (int idx2 : it->second) {
                    res.J_role_products++;
                    const auto& e2 = M2[idx2];
                    Vec4 diff_v = sub4(rhs, e2.f);
                    Vec4 num = circ_mat_mul_row(J.B_row0, diff_v);
                    Vec4 pp;
                    for (int c = 0; c < 4; ++c) {
                        if (num[c] % J.D_star != 0) res.exact_div_ok = false;
                        pp[c] = num[c] / J.D_star;
                    }
                    int delta = (int)tot4(pp);
                    Key4 key{delta, (int)pp[1], (int)pp[3], (int)mod_pos(pp[2], 11)};
                    auto& rb = R[key];
                    // Unpack role masks and insert product + endpoint reversal
                    uint32_t m0 = e0.role_mask, m1 = e1.role_mask, m2 = e2.role_mask;
                    int r0s[28], r1s[28], r2s[28], n0 = 0, n1 = 0, n2 = 0;
                    for (uint32_t tmp = m0; tmp; tmp &= tmp - 1) r0s[n0++] = __builtin_ctz(tmp);
                    for (uint32_t tmp = m1; tmp; tmp &= tmp - 1) r1s[n1++] = __builtin_ctz(tmp);
                    for (uint32_t tmp = m2; tmp; tmp &= tmp - 1) r2s[n2++] = __builtin_ctz(tmp);
                    for (int a = 0; a < n0; ++a) {
                        int eta0 = r0s[a];
                        for (int b = 0; b < n1; ++b) {
                            int eta1 = r1s[b];
                            for (int c = 0; c < n2; ++c) {
                                int eta2 = r2s[c];
                                set_role_bit(rb, eta0 + 28 * eta1 + 784 * eta2);
                                set_role_bit(rb, eta2 + 28 * eta1 + 784 * eta0);
                            }
                        }
                    }
                }
            }
        }
    }

    res.R_keys = (i64)R.size();
    std::array<std::set<std::pair<int, int>>, 3> S_by_delta;
    for (const auto& [k, rb] : R) {
        if (k.delta >= -1 && k.delta <= 1) {
            res.R_keys_by_delta[k.delta + 1]++;
            S_by_delta[k.delta + 1].insert({k.B, k.C});
        }
        res.R_bits += popcount_role_bits(rb);
    }
    res.S_size = (i64)(S_by_delta[0].size() + S_by_delta[1].size() + S_by_delta[2].size());

    // 3. Forward scan F
    std::unordered_map<Key4, RoleBits, Key4Hash> F;
    const int UM_B = rd.U_B[RawData::M];
    const int UM_C = rd.U_C[RawData::M];

    for (int di = 0; di < 3; ++di) {
        int delta = di - 1;
        if (S_by_delta[di].empty()) continue;
        std::vector<std::pair<int, int>> S_vec(S_by_delta[di].begin(), S_by_delta[di].end());
        // Precompute fast filter on B_B in [-1024, 1024]
        constexpr int B_OFF = 1024;
        std::vector<std::vector<std::pair<int, int>>> cand_by_BB(2 * B_OFF + 1);
        int gmnB = fld.global_min_B[di], gmxB = fld.global_max_B[di];
        for (int BB = -B_OFF; BB <= B_OFF; ++BB) {
            for (const auto& [Bp, Cp] : S_vec) {
                int needB = Bp - BB;
                if (needB >= gmnB && needB <= gmxB) {
                    cand_by_BB[BB + B_OFF].push_back({Bp, Cp});
                }
            }
        }

        const auto& bks = fld.buckets[di];
        for (int I = 0; I < RawData::M; ++I) {
            int aI = rd.tile_seq[I];
            int UI_B = rd.U_B[I], UI_C = rd.U_C[I];
            for (int Jp = 0; Jp < RawData::M; ++Jp) {
                int aJ = rd.tile_seq[Jp];
                int UJ_B = rd.U_B[Jp], UJ_C = rd.U_C[Jp];
                for (int s = -1; s <= 1; ++s) {
                    auto [rho, H] = euc_div(2 * Jp - I + s, RawData::M);
                    int BB = UI_B - 2 * UJ_B + rd.U_B[H] + rho * UM_B;
                    if (BB < -B_OFF || BB > B_OFF) continue;
                    const auto& cands = cand_by_BB[BB + B_OFF];
                    if (cands.empty()) continue;
                    int BC = UI_C - 2 * UJ_C + rd.U_C[H] + rho * UM_C;
                    int aH = rd.tile_seq[H];
                    const auto& bk = bks[ForwardLocalData::bidx(s, aI, aJ, aH)];
                    if (bk.min_B > bk.max_B) continue;
                    bool grid_hit = false;
                    int rho_mod11 = (int)mod_pos(38699LL * rho, 11);
                    for (const auto& [Bp, Cp] : cands) {
                        int needB = Bp - BB;
                        int needC = Cp - BC;
                        if (needB < bk.min_B || needB > bk.max_B || needC < bk.min_C || needC > bk.max_C)
                            continue;
                        auto it = bk.map_L.find(ForwardLocalData::pack_L(needB, needC));
                        if (it == bk.map_L.end()) continue;
                        grid_hit = true;
                        for (const auto& tijk : it->second) {
                            res.F_offset_triples++;
                            int p0 = 129 * I + tijk.i;
                            int p1 = 129 * Jp + tijk.j;
                            int p2 = 129 * H + tijk.k;
                            const ObsSet& o0 = O[p0];
                            const ObsSet& o1 = O[p1];
                            const ObsSet& o2 = O[p2];
                            for (int q0 = 0; q0 < o0.count; ++q0) {
                                int d0 = o0.p[q0].d, e0 = o0.p[q0].eta;
                                for (int q1 = 0; q1 < o1.count; ++q1) {
                                    int d1 = o1.p[q1].d, e1 = o1.p[q1].eta;
                                    for (int q2 = 0; q2 < o2.count; ++q2) {
                                        res.F_joint_obs++;
                                        int d2 = o2.p[q2].d, e2 = o2.p[q2].eta;
                                        int r11 = (rho_mod11 + d0 - 2 * d1 + d2 + 22) % 11;
                                        Key4 fk{delta, Bp, Cp, r11};
                                        set_role_bit(F[fk], e0 + 28 * e1 + 784 * e2);
                                    }
                                }
                            }
                        }
                    }
                    if (grid_hit) res.F_grids_hit++;
                }
            }
        }
    }

    res.F_keys = (i64)F.size();
    for (const auto& [k, rb] : F) res.F_bits += popcount_role_bits(rb);

    // 4. Intersect R and F at all keys of R
    for (const auto& [k, rb_R] : R) {
        auto it = F.find(k);
        if (it == F.end()) continue;
        res.shared_keys++;
        const auto& rb_F = it->second;
        for (int w = 0; w < 343; ++w) {
            res.intersection_bits += __builtin_popcountll(rb_R[w] & rb_F[w]);
        }
    }

    // 5. Section 6.3 / 7.2 example key (-1, 359, 46, 6)
    Key4 exk{-1, 359, 46, 6};
    if (auto it = R.find(exk); it != R.end()) {
        res.ex_R_bits = popcount_role_bits(it->second);
        res.ex_bit_2387 = get_role_bit(it->second, 2387);
    }
    if (auto it = F.find(exk); it != F.end()) {
        res.ex_F_bits = popcount_role_bits(it->second);
        int b1 = 0 + 28 * 9 + 784 * 6;
        int b2 = 6 + 28 * 9 + 784 * 0;
        res.ex_F_exact_two = (res.ex_F_bits == 2 &&
                              get_role_bit(it->second, b1) &&
                              get_role_bit(it->second, b2));
    }

    return res;
}

// ============================================================================
// Check 8: Word Evaluation & Spot Checks (Section 2.5, Appendix C & D)
// ============================================================================

struct WordEvaluator {
    const BitTables& bt;
    const RawData& rd;
    const RepairLayer& J;
    const RepairLayer& K;
    std::array<int, 394> slot_to_stage{};
    std::array<int, 394> slot_to_bit{};

    WordEvaluator(const BitTables& b, const RawData& r, const RepairLayer& j, const RepairLayer& k)
        : bt(b), rd(r), J(j), K(k) {
        for (int t = 0; t < 31; ++t) {
            for (int bi = 0; bi < K_STAGE[t]; ++bi) {
                int v = bt.stage_start[t] + bi;
                slot_to_stage[v] = t;
                slot_to_bit[v] = bi;
            }
        }
    }

    int get_a(u128 n) const {
        int digits[64];
        int len = 0;
        while (n > 0) {
            digits[len++] = (int)(n % 68);
            n /= 68;
        }
        int x = 30;
        for (int i = len - 1; i >= 0; --i) x = sigma_val(x, digits[i]);
        return x;
    }

    uint32_t get_stage_E(int t, u128 n) const {
        u128 m = n / 68;
        int r = (int)(n % 68);
        if (is_rec_case(t, r)) return get_stage_E(r / 2, m);
        int a = get_a(n);
        int b = beta_cat(t, a);
        int idx = bt.pair_to_idx[t][b][r];
        return ((m & 1U) ? bt.odd_entry[t][idx].E : bt.ordinary[t][idx].E);
    }

    uint32_t get_stage_D(int t, u128 n) const {
        if (t == 0) return get_a(n) > 0 ? 0b1111U : 0U;
        if (t == 30) return get_a(n) == 30 ? 0b111U : 0U;
        u128 m = n / 68;
        int r = (int)(n % 68);
        if (is_rec_case(t, r)) return get_stage_E(r / 2, m);
        int a = get_a(n);
        int b = beta_cat(t, a);
        int idx = bt.pair_to_idx[t][b][r];
        return ((m & 1U) ? bt.odd_entry[t][idx].D : bt.ordinary[t][idx].D);
    }

    uint8_t get_X(u128 pos) const {
        u128 row = pos / RawData::N;
        int off = (int)(pos % RawData::N);
        auto it = std::upper_bound(rd.slot_start.begin(), rd.slot_start.end(), off);
        if (it == rd.slot_start.begin()) return rd.tmpl[off];
        int v = (int)(it - rd.slot_start.begin()) - 1;
        int st = rd.slot_start[v];
        int tp = rd.slot_type[v];
        int ln = (int)rd.var_low[tp].size();
        if (off >= st + ln) return rd.tmpl[off];
        int t = slot_to_stage[v];
        int bi = slot_to_bit[v];
        uint32_t bits = get_stage_D(t, row);
        int bit = (int)((bits >> bi) & 1U);
        return (bit ? rd.var_high : rd.var_low)[tp][off - st];
    }

    template <typename PrevFn>
    uint8_t eval_layer(u128 pos, const RepairLayer& rl, PrevFn&& prev) const {
        u128 p = 2 + pos / (u128)rl.L;
        uint8_t cp = prev(p);
        uint8_t cpm1 = prev(p - 1);
        u128 o;
        int x = cp, d = 0;
        if (cp == cpm1) {
            o = p - 1;
            uint8_t nxt = prev(p + 1);
            d = (nxt - x + 4) & 3;
        } else {
            o = p;
            uint8_t nxt = prev(p + 1);
            if (nxt == cp) {
                uint8_t nxt2 = prev(p + 2);
                d = (nxt2 - x + 4) & 3;
            } else {
                d = 0;
            }
        }
        int a = (int)(pos + 2 * (u128)rl.L - (u128)rl.L * o);
        return rl.tiles[x][d][a];
    }

    uint8_t get_Y(u128 pos) const {
        return eval_layer(pos, J, [&](u128 p) { return get_X(p); });
    }

    uint8_t get_Z(u128 pos) const {
        return eval_layer(pos, K, [&](u128 p) { return get_Y(p); });
    }

    std::string slice_Z(u128 start, int len) const {
        std::string s;
        s.reserve(len);
        for (int i = 0; i < len; ++i) s.push_back(char('0' + get_Z(start + (u128)i)));
        return s;
    }
};

// Direct check that a finite prefix of Z under weights lam has no additive square
bool check_prefix_additive_square_free(const std::vector<uint8_t>& z_prefix, const Vec4& lam) {
    int n = (int)z_prefix.size();
    std::vector<i64> ps(n + 1, 0);
    for (int i = 0; i < n; ++i) ps[i + 1] = ps[i] + lam[z_prefix[i]];
    for (int i = 0; i < n; ++i) {
        for (int h = 1; i + 2 * h <= n; ++h) {
            if (ps[i + h] - ps[i] == ps[i + 2 * h] - ps[i + h]) return false;
        }
    }
    return true;
}

int main() {
    std::cout << "=== Independent Verification of Four-Integer Additive-Square-Free Word ===\n";

    // Parse tables
    BitTables bt = build_bit_tables();
    RawData rd = build_raw_data();
    RepairLayer J = build_layer(false);
    RepairLayer K = build_layer(true);

    bool parse_ok = bt.parse_ok && rd.ok && J.ok && K.ok;
    std::cout << "[0] Table parsing & basic invariants: " << (parse_ok ? "PASS" : "FAIL")
              << " (ord=" << bt.total_ordinary << ", rep=" << bt.total_replacements << ")\n";
    if (!parse_ok) {
        std::cout << "    Errors: bt=" << bt.err << " rd=" << rd.err << " J=" << J.err << " K=" << K.err << "\n";
        std::cout << "{\"result\": \"FAILS\", \"checked\": \"table parsing\", \"not_checked\": \"subsequent checks\", "
                  << "\"control\": \"ACCEPTED\", \"numbers\": \"parse error\"}\n";
        return 0;
    }

    // Check 1: Ternary obstruction
    TernaryResult tr = check_ternary_obstruction();
    std::cout << "[1] Table 1.1 ternary obstruction: " << (tr.ok ? "PASS" : "FAIL")
              << " (len7=" << tr.surviving[7] << ", len8=" << tr.surviving[8] << ")\n";

    // Check 2: Path Lemma (Appendix A)
    PathLemmaResult pl = verify_path_lemma(bt);
    std::cout << "[2] Appendix A Path Lemma (Lemma 3.2): " << (pl.ok ? "PASS" : "FAIL")
              << " (triples=" << pl.triples << ", left=" << pl.left_tests << ", sign=" << pl.sign_tests << ")";
    if (!pl.ok) std::cout << " reason=" << pl.fail_reason;
    std::cout << "\n";

    // Check 3: Raw word Proposition 3.1
    RawPropResult rp = check_raw_proposition(rd, bt);
    std::cout << "[3] Section 3 Raw Word (Prop 3.1): " << (rp.ok ? "PASS" : "FAIL")
              << " (dB=[" << rp.min_dB << "," << rp.max_dB << "], dC=[" << rp.min_dC << "," << rp.max_dC
              << "], zero_diffs=" << rp.zero_diff_count << " in [" << rp.zero_diff_min << "," << rp.zero_diff_max
              << "], third_triples=" << rp.third_triples << ", inputs=" << rp.distinct_inputs << ")";
    if (!rp.ok) std::cout << " reason=" << rp.err;
    std::cout << "\n";

    // Check 4: Rebasing (Section 4.2, Lemma 4.1, Table 4.1)
    RebaseResult rbJ = check_rebasing(J, false);
    RebaseResult rbK = check_rebasing(K, true);
    std::cout << "[4] Section 4 Rebasing J (Table 4.1): " << (rbJ.ok ? "PASS" : "FAIL")
              << " (eq_pairs=" << rbJ.equal_pairs << ", cuts=" << rbJ.cuts << ", keys=" << rbJ.keys
              << ", ktriples=" << rbJ.key_triples << ", ctriples=" << rbJ.cut_triples
              << ", fail=" << rbJ.failed_triples << ")\n";
    std::cout << "[4] Section 4 Rebasing K (Table 4.1): " << (rbK.ok ? "PASS" : "FAIL")
              << " (eq_pairs=" << rbK.equal_pairs << ", cuts=" << rbK.cuts << ", keys=" << rbK.keys
              << ", ktriples=" << rbK.key_triples << ", ctriples=" << rbK.cut_triples
              << ", fail=" << rbK.failed_triples << ")\n";

    // Check 5: Lattice reduction (Section 5)
    LatticeResult lat = check_lattice(J, K);
    std::cout << "[5] Section 5 Lattice & 8 candidates: " << (lat.ok ? "PASS" : "FAIL")
              << " (candidates=" << lat.candidates.size() << ")";
    if (!lat.ok) std::cout << " reason=" << lat.err;
    std::cout << "\n";

    // Check 6 & 7: Inverse Catalogue R and Forward Exclusion F
    InverseContext ictx = build_inverse_context(J, K);
    auto O_obs = build_forward_obs(rd);
    ForwardLocalData fld;
    fld.init(rd);

    ExclusionResult ex = run_inverse_and_forward_exclusion(lat.candidates, J, K, ictx, rd, O_obs, fld);
    bool ex_counts_ok = ictx.ok && ex.exact_div_ok &&
        ex.ordered_K_lifts == 14432 &&
        ex.distinct_middle == 2936 &&
        ex.J_role_products == 52285 &&
        ex.R_keys == 633 &&
        ex.R_keys_by_delta[0] == 137 && ex.R_keys_by_delta[1] == 330 && ex.R_keys_by_delta[2] == 166 &&
        ex.R_bits == 334312 &&
        ex.S_size == 300 &&
        ex.F_grids_hit == 1338 &&
        ex.F_offset_triples == 43652 &&
        ex.F_joint_obs == 136648 &&
        ex.F_keys == 983 &&
        ex.F_bits == 42131 &&
        ex.shared_keys == 186 &&
        ex.intersection_bits == 0 &&
        ex.ex_R_bits == 63 && ex.ex_bit_2387 && ex.ex_F_exact_two;

    std::cout << "[6-7] Inverse R & Forward F exclusion (Table 7.1): " << (ex_counts_ok ? "PASS" : "FAIL") << "\n"
              << "    R: K_lifts=" << ex.ordered_K_lifts << ", mid=" << ex.distinct_middle
              << ", J_prod=" << ex.J_role_products << ", keys=" << ex.R_keys
              << " (" << ex.R_keys_by_delta[0] << "," << ex.R_keys_by_delta[1] << "," << ex.R_keys_by_delta[2]
              << "), bits=" << ex.R_bits << "\n"
              << "    F: S=" << ex.S_size << ", grids=" << ex.F_grids_hit
              << ", off_triples=" << ex.F_offset_triples << ", obs=" << ex.F_joint_obs
              << ", keys=" << ex.F_keys << ", bits=" << ex.F_bits << "\n"
              << "    Intersection: shared_keys=" << ex.shared_keys
              << ", shared_bits=" << ex.intersection_bits
              << ", ex(-1,359,46,6): R_bits=" << ex.ex_R_bits
              << ", bit2387=" << ex.ex_bit_2387 << ", F_exact_two=" << ex.ex_F_exact_two << "\n";

    // Check 8: Word evaluation & regression checks (Section 2.5, Appendix C, Appendix D)
    WordEvaluator we(bt, rd, J, K);
    bool word_ok = true;
    std::string x12, y12;
    for (int i = 0; i < 12; ++i) {
        x12.push_back(char('0' + we.get_X((u128)i)));
        y12.push_back(char('0' + we.get_Y((u128)i)));
    }
    if (x12 != "313300201300" || y12 != "311003020030") word_ok = false;

    u128 p10_20 = 1, p10_30 = 1;
    for (int i = 0; i < 20; ++i) p10_20 *= 10;
    for (int i = 0; i < 30; ++i) p10_30 *= 10;

    const std::vector<std::pair<u128, std::string>> spots = {
        {0, "2032313032030103"},
        {113, "1012023212320323"},
        {3077, "0203231303203010"},
        {471703264, "2131030230131210"},
        {p10_20, "3123130313212023"},
        {p10_30, "2312101213103231"}
    };
    for (const auto& [pos, exp] : spots) {
        if (we.slice_Z(pos, 16) != exp) word_ok = false;
    }
    // Appendix D querydemo: u(33254284044) == 341747 (Z symbol 0)
    const Vec4 lam = {341747, 1, 241774791, 241702884};
    if (lam[we.get_Z((u128)33254284044ULL)] != 341747) word_ok = false;

    // Appendix C: compare all 4624 terms of sigma^2(30) with digit algorithm
    for (int r1 = 0; r1 < 68; ++r1) {
        int s1 = sigma_val(30, r1);
        for (int r2 = 0; r2 < 68; ++r2) {
            int s2 = sigma_val(s1, r2);
            if (we.get_a((u128)(68 * r1 + r2)) != s2) word_ok = false;
        }
    }

    // Direct prefix check on first 4000 terms of u: no additive square + every 8 contains all 4 letters
    std::vector<uint8_t> z4000(4000);
    for (int i = 0; i < 4000; ++i) z4000[i] = we.get_Z((u128)i);
    bool prefix_ok = check_prefix_additive_square_free(z4000, lam);
    for (int i = 0; i + 8 <= 4000; ++i) {
        int mask = 0;
        for (int j = 0; j < 8; ++j) mask |= (1 << z4000[i + j]);
        if (mask != 0b1111) prefix_ok = false;
    }
    std::cout << "[8] Section 2.5 / App C & D word queries & 4000-term direct check: "
              << ((word_ok && prefix_ok) ? "PASS" : "FAIL") << "\n";

    // ========================================================================
    // NEGATIVE CONTROLS (all must be REJECTED by the exact same checkers)
    // ========================================================================
    // NC1: Pass an actually occurring difference z_bad = (1, 0, -1, 0) (occurs at cuts (0,1,2) in Z,
    //      representing corrupted colliding labels lam_0 == lam_2) to the exact same exclusion engine.
    ExclusionResult nc1 = run_inverse_and_forward_exclusion({{1, 0, -1, 0}}, J, K, ictx, rd, O_obs, fld);
    bool nc1_rejected = (nc1.intersection_bits > 0);

    // NC2: Corrupt 1 bit in stage 1 ordinary entry 01.000 and run the exact same Path Lemma verifier.
    BitTables bt_corrupt = bt;
    bt_corrupt.ordinary[1][0].D ^= 1U;
    PathLemmaResult nc2 = verify_path_lemma(bt_corrupt);
    bool nc2_rejected = (!nc2.ok);

    // NC3: Test first 100 symbols of Z under corrupted 4-positive-integer alphabet {1, 2, 3, 4}
    //      using the exact same direct additive-square-free prefix checker.
    std::vector<uint8_t> z100(z4000.begin(), z4000.begin() + 100);
    bool nc3_rejected = !check_prefix_additive_square_free(z100, {1, 2, 3, 4});

    bool all_controls_rejected = nc1_rejected && nc2_rejected && nc3_rejected;
    std::cout << "[NC] Negative controls: "
              << "NC1(bad_target_bits=" << nc1.intersection_bits << ")=" << (nc1_rejected ? "REJECTED" : "ACCEPTED")
              << ", NC2(bit_flip_path)=" << (nc2_rejected ? "REJECTED" : "ACCEPTED")
              << ", NC3(bad_alphabet_1234)=" << (nc3_rejected ? "REJECTED" : "ACCEPTED") << "\n";

    bool all_holds = parse_ok && tr.ok && pl.ok && rp.ok && rbJ.ok && rbK.ok &&
                     lat.ok && ex_counts_ok && word_ok && prefix_ok;

    std::string result_str = all_holds ? "HOLDS" : "FAILS";
    std::string control_str = all_controls_rejected ? "REJECTED" : "ACCEPTED";

    std::cout << "{"
              << "\"result\": \"" << result_str << "\", "
              << "\"checked\": \"Table 1.1 ternary obstruction; Appendix A path lemma (704880 triples); Section 3 raw word bounds, 279 zero-diff offsets, 411445 third-count triples, no xxx; Section 4 rebasing for J and K (Table 4.1); Section 5 observation bounds, lattice basis, Cramer bounds, 8 nonzero candidates; Section 6-7 inverse catalogue R and forward scan F intersection (Table 7.1); Section 2.5 / App C & D word queries and 4000-term prefix check\", "
              << "\"not_checked\": \"none (all finite computational steps of Theorem 1.1 verified)\", "
              << "\"control\": \"" << control_str << "\", "
              << "\"numbers\": \"ternary_len8=" << tr.surviving[8]
              << ", path_triples=" << pl.triples
              << ", path_left=" << pl.left_tests
              << ", path_sign=" << pl.sign_tests
              << ", raw_dB=[" << rp.min_dB << "," << rp.max_dB << "]"
              << ", raw_dC=[" << rp.min_dC << "," << rp.max_dC << "]"
              << ", raw_third_triples=" << rp.third_triples
              << ", rebaseJ_fail=" << rbJ.failed_triples
              << ", rebaseK_fail=" << rbK.failed_triples
              << ", R_keys=" << ex.R_keys
              << ", R_bits=" << ex.R_bits
              << ", F_keys=" << ex.F_keys
              << ", F_bits=" << ex.F_bits
              << ", shared_keys=" << ex.shared_keys
              << ", intersection_bits=" << ex.intersection_bits
              << ", nc1_bits=" << nc1.intersection_bits << "\""
              << "}\n";
    return 0;
}
