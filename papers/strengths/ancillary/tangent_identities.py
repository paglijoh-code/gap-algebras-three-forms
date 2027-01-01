"""Verify both tangent identities as polynomials in fourteen indeterminates over ZZ."""
from itertools import combinations
import numpy as np
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

if not __debug__:
    raise RuntimeError("Enable assertions")

R, t, g, h, j, *coeff = ring("t g h j a b c d e f k l m n", ZZ)
u, v, q = 1-t*t, 2*t, 1+t*t
assert u*u+v*v == q*q
I = np.eye(7, dtype=object)


def scale(x, A):
    return A * np.asarray(x, dtype=object).reshape(())


def alternating(terms):
    A = np.zeros((7, 7, 7), dtype=object)
    for (a, b, c), x in terms:
        for i, l, k in ((a, b, c), (b, c, a), (c, a, b)):
            A[i-1, l-1, k-1], A[i-1, k-1, l-1] = x, -x
    return A


# Compute the scaled table q C in the adapted orthonormal frame.
lines = [(1,2,3), (1,4,5), (2,4,6), (3,4,7), (1,7,6), (2,5,7), (3,6,5)]
ordinary = alternating([(T, 1) for T in lines])
C = alternating([((1,2,3), u), ((4,5,6), -v)]
                + [((i, i+3, 7), q) for i in (1,2,3)]
                + [((i, l, k+3), v) for i,l,k in [(1,2,3), (2,3,1), (3,1,2)]]
                + [((i, l+3, k+3), -u) for i,l,k in [(1,2,3), (2,3,1), (3,1,2)]])
X = scale(q, I[:3])
X[2, 2], X[2, 3] = u, v


def cross(a, b):
    return (a @ ordinary) @ b


Y = np.stack([[(w-u*y).exquo(v) for w,y in zip(cross(X[i-2], X[i-1]), X[i])]
              for i in range(3)])
n = np.array([w.exquo(q) for w in cross(X[0], Y[0])], dtype=object)
B = np.vstack([X, Y, n])
assert np.array_equal(B@B.T, scale(q*q, I))
for i, l, k in combinations(range(7), 3):
    assert B[i] @ cross(B[l], B[k]) == C[i,l,k]*q*q

# A general stationary inverse metric. P is a nonzero multiple of the gradient.
M = np.zeros((7,7), dtype=object)
for i, a in enumerate((g, h, j)):
    M[i, i] = u*a
    M[i, i+3] = M[i+3, i] = v*a
M[np.triu_indices(4)[0]+3, np.triu_indices(4)[1]+3] = coeff
M[3:,3:] += np.triu(M[3:,3:], 1).T
P = (h*j, g*j, g*h)
z = u*q*q*g*h*j


def pair(A):
    return sum(y*A[i,i] for i,y in enumerate(P))


def trace(A):
    return sum(A[i,i] for i in range(7))


def rot(x):
    return x @ C


def vex(Y):
    return np.array([np.sum(A*Y) for A in C], dtype=object)


# K2 is q^2 K. Use the exterior square to avoid division by 2.
K2 = np.zeros_like(M)
for i, l in combinations(range(7), 2):
    for a, b in combinations(range(7), 2):
        w = M[i,a]*M[l,b] - M[i,b]*M[l,a]
        if w:
            K2 += scale(w, np.outer(C[:,i,l], C[:,a,b]))
M2 = M @ M
M3 = M2 @ M
a, b, d, e2 = trace(M), trace(M2), trace(M3), trace(M@K2)

# Scalar shift, multiply by 12 q^2.
T = scale(q*q, -6*M3 + scale(6*a, M2) + scale(b-a*a, M)) + 3*(M@K2 + K2@M)
assert pair(T) == 12*q*q*z*pair(I)
print("Scalar identity over ZZ passed")

# Angular motions, multiply by 144 q^3.
W = vex(-scale(24*a, K2@M) + 72*K2@M2)
for i, x in enumerate(I):
    A, D = rot(x), rot(M@x)
    y2 = scale((2*a**3 - 6*a*b + 4*d)*q*q - 4*e2, x)
    y2 += scale(q*q, scale(4*b-12*a*a, M@x) + scale(12*a, M2@x) - 4*M3@x)
    T = M@rot(y2) + scale(36*q*q, (M3-scale(a, M2))@A@M)
    T += 36*K2@(M@D - D@M) - 24*K2@A@M2 - 36*K2@M@A@M - 48*M@K2@A@M
    lhs = 2*pair(T) + W[i]*pair(I)
    rhs = 144*q*q*z*pair(M@A-A@M)
    assert lhs == rhs
    print("Angular identity over ZZ passed", i+1, len(lhs))
