"""Order-seven exact certificate for a wider conditional mixed exclusion tile."""

from math import comb

import sympy as sp


Q = sp.Rational
s = sp.sqrt(2)
h, E, u, v = sp.symbols("h E u v", real=True)
a0, a1 = Q(101, 200), Q(203, 400)
b0, b1 = Q(353, 250), Q(1413, 1000)
g = Q(33, 20)


def nonnegative(constant):
    constant = sp.expand(constant)
    y = constant.coeff(s)
    x = sp.expand(constant-y*s)
    assert x.is_Rational and y.is_Rational
    if x >= 0 and y >= 0:
        return True
    if x < 0 and y <= 0:
        return False
    if y >= 0:
        return 2*y**2 >= x**2
    return x**2 >= 2*y**2


def positive_energy_box(expr, elo=None, ehi=None):
    inputs = {h: a0+(a1-a0)*u}
    if elo is not None:
        inputs[E] = elo+v if ehi is None else elo+(ehi-elo)*v
    polynomial = sp.Poly(sp.expand(expr.subs(inputs)), u, v)
    if polynomial.is_zero:
        return True
    n, m = polynomial.degree(u), polynomial.degree(v)
    for i in range(n+1):
        for j in range(m+1):
            b = sum(
                polynomial.coeff_monomial(u**k*v**q)
                * Q(comb(i, k), comb(n, k))
                * (1 if ehi is None else Q(comb(j, q), comb(m, q)))
                for k in range(i+1)
                for q in ((j,) if ehi is None else range(j+1))
            )
            if not nonnegative(b):
                return False
    return True


def verify_bisect(expr, start, end, depth=0):
    if positive_energy_box(expr, start, end):
        return 1
    assert depth < 10, (start, end)
    mid = (start+end)/2
    return verify_bisect(expr, start, mid, depth+1) + verify_bisect(expr, mid, end, depth+1)


def power_comparison(base, exponent, ceiling):
    left = int(base.p)**int(exponent.p) * int(ceiling.q)**int(exponent.q)
    right = int(base.q)**int(exponent.p) * int(ceiling.p)**int(exponent.q)
    return left < right


log_terms = [
    s*sum(Q((-1)**(j-k)*comb(2*k,k), 4**k) for k in range(j+1))
    for j in range(7)
]
C = [sp.Integer(1)]
for n in range(7):
    C.append(sp.expand(sum(C[n-j]*(E*log_terms[j]-2*h) for j in range(n+1))/(n+1)))
P = (-980*C[1]+1765*C[3]-2025*C[5]+1361*C[7])/1000
assert positive_energy_box(P.subs(E, 0) - Q(99, 100))
assert positive_energy_box(P + Q(7, 4), b0, b1)
assert positive_energy_box(P, 10)
pieces = verify_bisect(P, Q(3), Q(10))
print(f"order-seven polynomial: identity >= 0.99, light >= -1.75, "
      f"all tail nonnegative ({pieces} closed finite pieces)")

rlo = Q(17157, 100000)
alpha, beta = Q(68629, 100000), Q(68630, 100000)
ka, kblo, kbhi = Q(8258, 10000), Q(5874, 10000), Q(5878, 10000)
r = 3-2*s
assert nonnegative(r-rlo) and nonnegative(4*r-alpha) and nonnegative(beta-4*r)
assert beta < 1
assert not power_comparison(alpha, a1, ka)
assert not power_comparison(alpha, b1, kblo)
assert power_comparison(beta, b0, kbhi)

l2, l = Q(24, 25), Q(979, 1000)
assert l*l < l2
assert Q(99, 100) > Q(7, 4)*l2*kbhi
mu, nu = Q(7185, 10000), Q(19983, 10000)
assert nonnegative(mu-s*a1) and nonnegative(nu-s*b1)
assert mu < b0 < nu < 3 and b0+2 > 3
R_sigma = (mu-(b0-mu)*l2*kblo)/(3-mu)
R_epsilon = (nu+(nu-b0)*g*g*kbhi)/(3-nu)
assert R_sigma < Q(144, 1000) and R_epsilon < Q(2932, 1000)
assert Q(144, 1000)*Q(2932, 1000) < Q(13, 20)**2
assert 1+g*g*kbhi+Q(2932, 1000) < Q(111, 20)

d = b0-a1
pole_numerator = Q(2257, 1000)
assert 4*d*d-2*a1 > pole_numerator
S = ka*(1+rlo*2*d*d/a1+rlo**2*(
    pole_numerator**2/(24*a1*(a1-Q(1, 2))) + 4*(a0+d*d)**2/(3*a1*(a1+1))
))
assert S > Q(271, 100)
coefficient = Q(271, 100)-g*kbhi/l
assert coefficient > 0
assert coefficient*l2 > 1+Q(13, 20)
print("lambda_squared > 24/25, A_epsilon < 111/20, residual product < (13/20)^2")
print("odd multiplier > 271/100; mixed crossing violates the residual bound")
print(f"excluded: a=[{a0},{a1}], b=[{b0},{b1}], |lambda_eee| <= {g}")
