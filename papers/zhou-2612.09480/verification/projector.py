#!/usr/bin/env python3
"""Exact finite tests for the conductor projector in Section 10.

Character orthogonality and inversion give the integer phi(q)*P_R(x)
on units x. For k|q compare every residue mass modulo k, a stronger
test than comparing a single Fourier coefficient. For k not dividing q,
test invariance under the shift by q on Z/kZ, which annihilates every
primitive additive frequency. No roots of unity are approximated.
"""
from functools import lru_cache
from math import gcd, lcm

@lru_cache(None)
def divs(q):
    return tuple(t for t in range(1, q + 1) if q % t == 0)

@lru_cache(None)
def phi(q):
    return sum(gcd(x,q) == 1 for x in range(q))

@lru_cache(None)
def mu(q):
    if q == 1:
        return 1
    return -sum(mu(t) for t in divs(q) if t < q)

@lru_cache(None)
def kernel(q, R, a):
    return tuple(
        sum(mu(d//t) * phi(t) for d in divs(q) if d <= R
            for t in divs(d) if (x-a) % t == 0)
        if gcd(x,q) == 1 else 0
        for x in range(q))

def check():
    complete = 0
    tested = [0,0,0]
    for q in range(1,49):
        for a in sorted({v % q for v in (-7, -1, 1, 2, 5) if gcd(v,q) == 1}):
            full = tuple(phi(q)*int(x == a) for x in range(q))
            if kernel(q,q,a) != full:
                raise ArithmeticError(("full projector",q,a))
            complete += 1
            for R in range(1,13):
                coeff = kernel(q,R,a)
                for k in range(1,R+1):
                    for n in sorted({x % q for x in (0,1,2,3,-1,7)}):
                        left, right = [0]*k, [0]*k
                        for m in range(lcm(q,k)):
                            x = m*n % q
                            left[m % k] += full[x]
                            right[m % k] += coeff[x]
                        if gcd(n,q) != 1:
                            kind = 0
                            ok = not any(left) and not any(right)
                        elif q % k == 0:
                            kind = 1
                            expected = [0]*k
                            expected[(a*pow(n,-1,k)) % k] = phi(q)
                            ok = (left == right == expected)
                        else:
                            kind = 2
                            ok = all(v[j] == v[(j+q) % k] for v in (left,right)
                                     for j in range(k))
                        if not ok:
                            raise ArithmeticError(("marginal",q,a,R,k,n,left,right))
                        tested[kind] += 1
    print("Section 10 | Complete averages of D_q and P_R with e(hm/k)")
    print("q=1..48, R=1..12, k=1..R, selected a and n, all reduced h")
    print("Full projectors =",complete)
    print("Nonunit n =",tested[0])
    print("Unit n, k divides q =",tested[1])
    print("Unit n, k does not divide q =",tested[2])
    print("PASS |",sum(tested),"finite marginal tests over integers")

if __name__ == "__main__":
    check()
