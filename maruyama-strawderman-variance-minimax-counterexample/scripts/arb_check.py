# Rigorous enclosure (Arb ball arithmetic, python-flint) of the risk difference at beta = 0
# for n = 12, p = 10, a = 4:  Delta = (315/128) * int_0^1 (1-s^2)^4 [11 s^2 (phi(s)-1) - log phi(s)] ds,
# phi(s) = (s+4)/(3 s^3 + 12 s^2 + 16 s + 4), s = sqrt(1 - R^2).
from flint import acb, ctx
ctx.prec = 200
def f(s, _):
    phi = (s + 4) / (3*s**3 + 12*s**2 + 16*s + 4)
    return (1 - s*s)**4 * (11*s*s*(phi - 1) - phi.log())
print("Delta(0) =", acb.integral(f, 0, 1) * acb(315) / 128)
