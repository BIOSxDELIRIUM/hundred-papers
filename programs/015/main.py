# Exact check of the integer inequality for the 18/25 threshold.
# Claim: 50^50 * 7^7 * 43^43 * 82^82 < 32^32 * 100^100 * 25^50

def check_ineq(left, right):
    return left < right

left = (50**50) * (7**7) * (43**43) * (82**82)
right = (32**32) * (100**100) * (25**50)

ok = check_ineq(left, right)
print("original inequality holds:", ok)
if not ok:
    print("FAILS: original inequality is false")
    result = "FAILS"
else:
    result = "HOLDS"

# Negative control: corrupt 43^43 to 43^44. The same checker must reject it.
left_bad = (50**50) * (7**7) * (43**44) * (82**82)
ok_bad = check_ineq(left_bad, right)
print("control inequality holds:", ok_bad)
if ok_bad:
    print("control ACCEPTED (unexpected)")
    control = "ACCEPTED"
else:
    print("control REJECTED")
    control = "REJECTED"

import json
print(json.dumps({
    "result": result,
    "checked": "exact integer inequality 50^50*7^7*43^43*82^82 < 32^32*100^100*25^50",
    "not_checked": "certificates through order 13456; analytic tail; full Lieb inequality",
    "control": control,
    "numbers": "original left < right: True; corrupted left_bad < right: False"
}))
