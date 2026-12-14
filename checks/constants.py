"""Exact arithmetic for Notes 7 and 9. Each terminating decimal is a rational."""
from fractions import Fraction as F

# log 2 = 2 atanh(1/3), with a geometric bound on the positive tail
lo = 2 * sum(F(1, (2*i+1)*3**(2*i+1)) for i in range(8))
hi = lo + F(2,17*3**17) * F(9,8)
assert F(".69314") < lo < hi < F(".69315")
for j, u, target in [(3, F(16), F(".96")), (4, 32*F(".69314"), F(".999964"))]:
    ratio = sum((u-1)/(u-F(".69315")*i-F("1.1"))/2**i for i in range(1,j+1))
    assert ratio < target
    print("J =",j,"ratio upper bound =",ratio,"<",target)

def remainder(v):
    return 6*F(".7")**2/v + 4*F(".7")/v**2 + F("2.334")/v**3

assert remainder(F(".92")) < F("9.502")
assert remainder(F(".948")) < F("8.96")
r0 = F("1.38")*(1+7*F(".69"))+2-remainder(F(".92"))
r1 = F("1.3")*(5+F("1.38")-F(".34"))+2-remainder(F(".948"))
assert r0>F(".54") and r1>F(".89")
assert F("1.38")-(F(".34")+6*F(".7"))/64>F("1.3")
assert 6*F(".7")/(64*F("1.3")) < F(".052")
assert 1+F(".34")+F(".34")**2/2+F(".34")**3/6>F("1.4")
assert 1+F(".07")+F(".07")**2/2>F(16,15)
assert F(".04") * 20_000_000/16 > 36_525
print("large-J margin coefficients >",F(".54"),"and",F(".89"))

# Note 9. Bounds at the ends of the monotonicity ranges.
from math import factorial
assert 70_500_000_000_000**2 == 4_970_250_000_000_000_000_000_000_000
assert 2**24 < 20_000_000
assert F(4,16)+F(24,128)<F(1,2)
assert 4400**2 < 20_000_000 < 4500**2
assert sum(F(17**i,factorial(i)) for i in range(40))>20_000_000
assert F(".04")*4400/16 > 2+F(36525,4400)
assert hi*32 < 23 and 4*23**3 < 2**16
print("Note 9 numerical margins passed")

# Note 10. Two remaining margins after paying for the original sparse family.
assert F(".42") * 2**16 > 2 * 23**3
assert F(".03") * 2**32 > 2 * 45**3
assert hi * 64 < 45
assert (F(".83") * 16 - 1 - F(".51")) * 4400 > 2 * 17**3
print("Note 10 numerical margins passed")
