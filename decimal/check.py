"""Elementary arithmetic cross-checks with no threshold evaluation."""
from fractions import Fraction as F
from math import floor, ceil
from random import Random

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

lower, upper = F('0.02459461718255046'), F('0.02484')
E = F(17,32)
assert 11*E < 6
assert F(49,2000) < lower < upper < F(50,2000)
assert (floor(lower*10000)+1,ceil(upper*10000))==(246,249)
assert all(abs(1000*x-25) <= E for x in [lower,upper])
assert 245 < 10000*lower-E and 10000*upper+E < 249

random = Random(12826)
for i in range(100):
    x=lower+F(i+1,100)*(upper-lower)
    b = 25
    value = F(25,1000)
    for j in range(1,36):
        scale=10**(j+3)
        left=x-F(random.randrange(1001),16000*scale)
        right=left+F(1,16*scale)
        assert left<=x<=right
        c=floor(scale*(left+right)/2+F(1,2))
        d=c-10*b
        assert -5<=d<=5
        if j==1:
            assert d in [-4,-3,-2]
        value+=F(d,scale)
        assert value==F(c,scale)
        assert abs(value-x) <= E/scale
        assert F(c-1,scale)<x<F(c+1,scale)
        b=c
print("Checked the grid minimum and 3,500 steps on synthetic rational brackets.")
print("These synthetic test numbers are separate from the unknown threshold.")
