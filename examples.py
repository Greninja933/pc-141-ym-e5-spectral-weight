"""Exact arithmetic for the examples and a finite regression check of the formula."""
from fractions import Fraction as Q
from itertools import product

def cap(b, e, d, t, r=2):
    h = t - t**r
    return min(Q(1), (1+e)/b, (1+d-t**r)/(b**r-t**r), (e+d+h)/(b**r-b+h))

def quadratic(b, e, d):
    s = max(Q(0), min(Q(1, 2), (b-1-b*e-d)/(b-1+e)))
    return s, cap(b, e, d, s)

def witness(b, e, d, p, t, r=2):
    """Return the two compactified laws as weights at b,t and 1,0."""
    if p*(b**r-b) <= e+d:
        u = Q(0)
    else:
        # Use the scalar witness when it saturates the difference constraint.
        assert p*(b**r-b) == e+d+(1-p)*(t-t**r)
        u = t
    q = max(Q(0), p*b+(1-p)*u-e, p*b**r+(1-p)*u**r-d)
    assert 0 <= q <= 1 and 0 <= p <= 1 and 0 <= u <= 1 < b
    assert abs(p*b+(1-p)*u-q) <= e
    assert abs(p*b**r+(1-p)*u**r-q) <= d
    return u, q

def display(r, e, d, p, t):
    b, M = Q(2), Q(4)
    assert cap(b, e, d, t, r) == p
    assert witness(b, e, d, p, t, r) == (t, Q(1))
    print(f"r={r}  p={p}  alternative points {b}, {t}  comparator point 1")
    for j, budget in [(1, e), (r, d)]:
        alt = (p*b**j+(1-p)*t**j)/M**j
        ref = 1/M**j
        radius = budget/(2*M**j)
        mid = (alt+ref)/2
        assert abs(alt-mid) == abs(ref-mid) == radius
        print(f"  offset {j}h  alternative={alt}  comparator={ref}  common={mid} +/- {radius}")

if __name__ == "__main__":
    display(2, Q(1,4), Q(1,4), Q(11,36), Q(1,5))
    display(3, Q(1,8), Q(35,32), Q(1,4), Q(1,2))
    tests = 0
    regimes = [0, 0, 0]
    for b,e,d in product(map(Q, ["11/10","5/4","3/2","2","5/2","4","10"]),
                         [Q(i,12) for i in range(22)], [Q(i,10) for i in range(22)]):
        s,p = quadratic(b,e,d)
        regimes[0 if s == 0 else 2 if s == Q(1,2) else 1] += 1
        witness(b,e,d,p,s)
        assert p <= (1+4*(e+d))/(2*b-1)**2
        assert all(cap(b,e,d,Q(i,20)) <= p for i in range(21))
        tests += 1
    print(f"PASS. {tests} quadratic instances. Pivot at zero, interior, half = {regimes}.")
