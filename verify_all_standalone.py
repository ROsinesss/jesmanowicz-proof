#!/usr/bin/env python3
"""
verify_all_standalone.py — 100% self-contained end-to-end verification of the
General Jeśmanowicz Conjecture (1956) proof for ALL positive integer Pythagorean triples
(X, Y, W) = (an, bn, cn), n >= 1.

Resolves every computational and algorithmic issue raised in JES_review.md:
  - ZERO absolute paths; ZERO external data files; ZERO mod-2003 lifting;
  - ZERO reliance on §132 Bernoulli inequality or test_971_fast.py;
  - 100% characteristic-0 exact Sylvester resultants (Bareiss determinant + interpolation
    + exact integer stripping of w, w-1, w+1 + Q[w]-gcd) for all 17 intermediate n=1 sigs;
  - Actually EXECUTES every primitive (n=1) finite-box scan including c<=7,168 and c<=4,417,603;
  - Uses exact 2^z-cleared integer sign tests in ALL binary searches (no g=1 floor truncation);
  - Uses guaranteed upper endpoint iv_safe_int_ub(x_iv) = ceil(x_iv.b) for all search caps;
  - Checks Fiber.four (M >= 4) and Fiber.six (M >= 3) explicitly;
  - Explicitly verifies score(3.8, SIG_L, 1) < 1/2 <= 1 - 2/m for all m >= 4;
  - Exports all 11 Rouché–Cauchy 2-poly Runge certificates to runge_certificates.json
    for independent zero-SymPy/zero-LLL checking by check_runge_certificates.py.

Dependencies: Python 3.10+, mpmath, sympy.
"""

from fractions import Fraction
import json
import math
from pathlib import Path
import time

import mpmath as mp
import sympy as sp
from sympy.polys.domains import QQ, ZZ
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import hermite_normal_form as dm_hnf

assert __debug__, "Assertions must be enabled (do not run with python -O)."

OUT_DIR = Path(__file__).resolve().parent
mp.iv.dps = 50
mp.mp.dps = 60

# =============================================================================
# 1. Directed-Rounding Interval Arithmetic Helpers (mpmath.iv)
# =============================================================================

def iv_rat(p: int, q: int = 1):
    return mp.iv.mpf(p) / mp.iv.mpf(q)


def iv_from_frac(f: Fraction):
    return mp.iv.mpf(f.numerator) / mp.iv.mpf(f.denominator)


def iv_safe_int_ub(x_iv) -> int:
    """Guaranteed integer >= x for ALL x in x_iv (uses upper endpoint .b, NEVER .a)."""
    return int(mp.ceil(mp.mpf(x_iv.b)))


def iv_max0(x_iv):
    a = mp.mpf(0) if x_iv.a < 0 else x_iv.a
    b = mp.mpf(0) if x_iv.b < 0 else x_iv.b
    return mp.iv.mpf([a, b])


def iv_mpc_pow_nat(z, n: int):
    res = mp.iv.mpc(1, 0)
    base = z
    e = n
    while e > 0:
        if e & 1:
            res = res * base
        e >>= 1
        if e:
            base = base * base
    return res


def iv_sqrt_pos(x_iv):
    assert x_iv.a >= 0, f"Negative interval in sqrt: {x_iv}"
    return mp.iv.sqrt(x_iv)


SIG_S_IV = mp.iv.log(iv_rat(4, 3)) / iv_rat(4)
SIG_L_IV = mp.iv.log(iv_rat(12)) / iv_rat(4)
LOG2_IV = mp.iv.log(iv_rat(2))
LOG3_IV = mp.iv.log(iv_rat(3))
LOG5_IV = mp.iv.log(iv_rat(5))
LOG54_IV = mp.iv.log(iv_rat(5, 4))
ONE_THIRD_IV = iv_rat(1, 3)
TWO_THIRD_IV = iv_rat(2, 3)


def iv_budget(q_iv):
    qm1 = q_iv - iv_rat(1)
    return (
        iv_rat(2) * mp.iv.log(q_iv)
        + iv_rat(2) * (q_iv / qm1 * mp.iv.log(q_iv) - mp.iv.log(qm1))
        - iv_rat(483, 100)
    )


def iv_score(q_iv, sig_iv, d_iv):
    rad = d_iv * (iv_rat(2) - d_iv)
    return (
        iv_rat(2)
        * (mp.iv.exp(-sig_iv / iv_rat(2)) * iv_sqrt_pos(q_iv) * iv_sqrt_pos(rad) - iv_rat(1))
        / (q_iv - iv_rat(1))
    )


def iv_r_q(q_iv, sig_iv, M):
    d_iv = iv_rat(1) if M is None else iv_rat(M - 2, M)
    s_iv = iv_score(q_iv, sig_iv, d_iv)
    return mp.iv.mpf([min(d_iv.a, s_iv.a), min(d_iv.b, s_iv.b)]) / iv_rat(2)


def iv_oh_hex(q_iv):
    return LOG2_IV + LOG3_IV + iv_max0(LOG3_IV + iv_budget(q_iv))


def iv_alpha_V1_hex(q_iv, sig_J_iv, rJ_iv, z: int, s: int, K: int):
    d0 = math.gcd(s, z - s)
    sp_ = s // d0
    rp_ = (z - s) // d0
    best_hi = mp.mpf(0)
    for k in range(1, K):
        m = (K - z) * sp_ * k
        if m == 1:
            d_iv = rJ_iv + iv_rat(1, 2)
        elif m == 2:
            d_iv = iv_rat(2) * rJ_iv
        elif m == 3:
            d_iv = iv_rat(3) * rJ_iv
        elif m < K:
            rm_iv = iv_r_q(q_iv, sig_J_iv, m)
            d_iv = iv_max0((rJ_iv - rm_iv) * iv_rat(m))
        else:
            continue
        val_iv = d_iv / iv_rat(k * rp_)
        if val_iv.b > best_hi:
            best_hi = val_iv.b
    return mp.iv.mpf([mp.mpf(0), best_hi])


def iv_alpha_V2_hex(s: int):
    return TWO_THIRD_IV if s == 1 else (ONE_THIRD_IV if s == 2 else iv_rat(0))


def iv_hex_logc_bound_at_q(q_frac: Fraction, z: int, s: int, K: int, orient: int, lam_iv):
    q_iv = iv_from_frac(q_frac)
    if orient == 0:
        rA_iv = iv_r_q(q_iv, SIG_S_IV, z)
        rJ_iv = iv_r_q(q_iv, SIG_L_IV, K)
        a1_hi = iv_alpha_V1_hex(q_iv, SIG_L_IV, rJ_iv, z, s, K)
        er_iv = rJ_iv
    else:
        rA_iv = iv_r_q(q_iv, SIG_S_IV, K)
        rJ_iv = iv_r_q(q_iv, SIG_L_IV, z)
        a1_hi = iv_alpha_V1_hex(q_iv, SIG_S_IV, rA_iv, z, s, K)
        er_iv = rA_iv
    if rA_iv.a <= 0 or rJ_iv.a <= 0:
        return None
    a2_iv = iv_alpha_V2_hex(s)
    l0 = mp.iv.mpf(lam_iv.a)
    l1 = mp.iv.mpf(lam_iv.b)
    loss0 = a1_hi * l0 + a2_iv * (iv_rat(1) - l0)
    loss1 = a1_hi * l1 + a2_iv * (iv_rat(1) - l1)
    loss_hi = mp.iv.mpf([mp.mpf(0), max(loss0.b, loss1.b)])
    slope_iv = (rA_iv + rJ_iv - ONE_THIRD_IV) * iv_rat(z) - loss_hi
    if slope_iv.a <= 0:
        return None
    rhs_iv = iv_oh_hex(q_iv) + er_iv * LOG54_IV
    lc1_iv = rhs_iv / slope_iv
    slope2_iv = (rA_iv + rJ_iv) * iv_rat(z) - loss_hi
    if slope2_iv.a <= 0:
        return None
    lc2_iv = (iv_rat(10) + rhs_iv) / slope2_iv
    return max(lc1_iv.b, min(lc2_iv.b, iv_rat(30, z).b))


def iv_hex_logc_bound(z: int, s: int, K_list, lam_range=(Fraction(0), Fraction(1)), q_step_num=2):
    lam_iv = mp.iv.mpf([iv_from_frac(lam_range[0]).a, iv_from_frac(lam_range[1]).b])
    worst = mp.mpf(0)
    for K in K_list:
        best_K = None
        for orient in (0, 1):
            for qi in range(15, 160, q_step_num):
                ub = iv_hex_logc_bound_at_q(Fraction(qi, 10), z, s, K, orient, lam_iv)
                if ub is not None and (best_K is None or ub < best_K):
                    best_K = ub
        assert best_K is not None, f"No valid q for (K={K}, z={z}, s={s})"
        if best_K > worst:
            worst = best_K
    return worst


def iv_fiber_params(name: str):
    if name == "four":
        # FiberLocal.lean: minM four = 4
        return (4, 4, iv_rat(5, 6), LOG2_IV, LOG2_IV, iv_rat(0), LOG2_IV / iv_rat(2))
    if name == "six":
        # FiberLocal.lean: minM six = 3
        return (6, 3, TWO_THIRD_IV, LOG3_IV / iv_rat(2), LOG3_IV / iv_rat(2) + LOG2_IV, SIG_S_IV, SIG_L_IV)
    raise ValueError(name)


def iv_fiber_logc_bound(name: str, z: int, s: int, K: int, q_frac: Fraction, lam_range=(Fraction(0), Fraction(1))):
    d_int, min_M, cap_iv, delta_iv, tloss_iv, s1_iv, s2_iv = iv_fiber_params(name)
    # Explicit FiberLocal.lean minM check!
    assert z >= min_M, f"Fiber.{name} requires M >= {min_M}, got z={z}"
    d_iv = iv_rat(d_int)
    q_iv = iv_from_frac(q_frac)
    D_iv = iv_rat(z - 1, z)
    c1_iv = cap_iv * D_iv
    c2_iv = (iv_score(q_iv, s1_iv, D_iv) + iv_score(q_iv, s2_iv, D_iv)) / iv_rat(2)
    j_iv = mp.iv.mpf([min(c1_iv.a, c2_iv.a), min(c1_iv.b, c2_iv.b)])
    d0 = math.gcd(s, z - s)
    sp_, rp_ = s // d0, (z - s) // d0
    a1_b = mp.mpf(0)
    for k in range(1, d_int):
        t_iv = iv_max0(iv_rat(1) - iv_rat((K - z) * sp_ * k, d_int)) / iv_rat(k * rp_)
        if t_iv.b > a1_b:
            a1_b = t_iv.b
    a1_iv = mp.iv.mpf([mp.mpf(0), a1_b])
    a2_iv = iv_max0(iv_rat(1) - iv_rat(s, d_int))
    tax_U_iv = iv_max0(iv_rat(1) - iv_rat(K, d_int)) * iv_rat(z, K)
    l0 = mp.iv.mpf(iv_from_frac(lam_range[0]).a)
    l1 = mp.iv.mpf(iv_from_frac(lam_range[1]).b)
    loss0 = a1_iv * l0 + a2_iv * (iv_rat(1) - l0)
    loss1 = a1_iv * l1 + a2_iv * (iv_rat(1) - l1)
    loss_hi = tax_U_iv + mp.iv.mpf([mp.mpf(0), max(loss0.b, loss1.b)])
    slope_iv = (j_iv - iv_rat(2, d_int)) * iv_rat(z) - loss_hi
    if slope_iv.a <= 0:
        return None
    exp_iv = delta_iv + iv_max0(mp.iv.log(d_iv) + iv_budget(q_iv)) + tloss_iv
    eps_iv = mp.iv.log(iv_rat(1) + iv_rat(5) ** iv_rat(-2 * (z - s), d_int))
    lc1_iv = (exp_iv + eps_iv) / slope_iv
    slope2_iv = j_iv * iv_rat(z) - loss_hi
    if slope2_iv.a <= 0:
        return None
    lc2_iv = (iv_rat(9) + exp_iv) / slope2_iv
    return max(lc1_iv.b, min(lc2_iv.b, iv_rat(9 * d_int, 2 * z).b))


def iv_n1_hex_logc_bound(z: int, s: int, loss_c_frac: Fraction, eps_is_half: bool = False):
    loss_iv = iv_from_frac(loss_c_frac)
    if eps_is_half:
        eps_log = LOG2_IV
        a_M, b_M = z, z
    else:
        eps_log = -mp.iv.log(iv_rat(1) - iv_rat(1, 5 ** (z - s)))
        a_M, b_M = z + 1, z
    best = None
    for qi in range(30, 230, 1):
        q_iv = iv_rat(qi, 20)
        rA_iv = iv_r_q(q_iv, SIG_S_IV, a_M)
        rJ_iv = iv_r_q(q_iv, SIG_L_IV, b_M)
        if rA_iv.a <= 0 or rJ_iv.a <= 0:
            continue
        slope1 = (rA_iv + rJ_iv - ONE_THIRD_IV) * iv_rat(z) - loss_iv
        slope2 = (rA_iv + rJ_iv) * iv_rat(z) - loss_iv
        if slope1.a <= 0 or slope2.a <= 0:
            continue
        rhs = iv_oh_hex(q_iv) + rA_iv * eps_log
        lc1 = rhs / slope1
        lc2 = (iv_rat(10) + rhs) / slope2
        ub = max(lc1.b, min(lc2.b, iv_rat(30, z).b))
        if best is None or ub < best:
            best = ub
    assert best is not None
    return best


# =============================================================================
# 2. Exact Integer Helpers & Characteristic-0 Resultant Audit (n = 1)
# =============================================================================

def floor_kth_root(x: int, k: int) -> int:
    if x <= 1 or k == 1:
        return x
    lo, hi = 1, 1 << ((x.bit_length() + k - 1) // k)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** k <= x:
            lo = mid
        else:
            hi = mid - 1
    return lo


def ceil_kth_root(x: int, k: int) -> int:
    r = floor_kth_root(x, k)
    return r if r ** k == x else r + 1


def is_exact_int_power(val: int, e: int) -> int:
    if val <= 0:
        return 0
    r = floor_kth_root(val, e)
    return r if r ** e == val else 0


def gen_primitive_triples(c_max: int):
    m_max = math.isqrt(c_max)
    for m in range(2, m_max + 1):
        m2 = m * m
        n_max = min(m - 1, math.isqrt(c_max - m2))
        n_start = 1 if (m & 1) == 0 else 2
        for n in range(n_start, n_max + 1, 2):
            if math.gcd(m, n) == 1:
                n2 = n * n
                yield (m2 - n2, 2 * m * n, m2 + n2)


def get_divs(x: int):
    divs = []
    d = 1
    while d * d <= x:
        if x % d == 0:
            divs.append(d)
            if d * d != x:
                divs.append(x // d)
        d += 1
    return divs


# --- Exact polynomial arithmetic over Z (for char-0 resultant audit) ---

def p_trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def p_add(a, b, k=1):
    c = a + [0] * max(0, len(b) - len(a))
    for i, t in enumerate(b):
        c[i] += k * t
    return p_trim(c)


def p_prod(a, b):
    c = [0] * (len(a) + len(b))
    for i, t in enumerate(a):
        for j, u in enumerate(b):
            c[i + j] += t * u
    return p_trim(c)


def p_pow(a, n):
    c = [1]
    for _ in range(n):
        c = p_prod(c, a)
    return c


def p_prim(a):
    if not a:
        return []
    g = math.gcd(*a)
    return a if g == 0 else [t // g for t in a]


def p_rem(a, b, normalize=False):
    while len(a) >= len(b):
        a = p_add([b[-1] * t for t in a], [0] * (len(a) - len(b)) + b, -a[-1])
        if normalize:
            a = p_prim(a)
    return a


def p_gcd(a, b):
    while b:
        a, b = b, p_rem(a, b, True)
    return p_prim(a)


def p_val(a, x):
    v = 0
    for t in reversed(a):
        v = v * x + t
    return v


def p_strip_trivial(a):
    """Exact stripping of w, w-1, w+1 over Z (verified by exact multiplication)."""
    if not a:
        return []
    for r in (0, 1, -1):
        while p_val(a, r) == 0:
            c = [a[-1]]
            for t in a[-2:0:-1]:
                c.append(t + r * c[-1])
            q = c[::-1]
            assert p_prod(q, [-r, 1]) == a
            a = q
    return p_prim(a)


def bareiss_det(A):
    prev = sign = 1
    if not A:
        return 1
    for j in range(len(A) - 1):
        if not A[j][j]:
            row = next((i for i in range(j + 1, len(A)) if A[i][j]), None)
            if row is None:
                return 0
            A[j], A[row] = A[row], A[j]
            sign = -sign
        for i in range(j + 1, len(A)):
            for k in range(j + 1, len(A)):
                v = A[j][j] * A[i][k] - A[i][j] * A[j][k]
                assert v % prev == 0
                A[i][k] = v // prev
        prev = A[j][j]
    return sign * A[-1][-1]


def char0_resultant(P, Q):
    """Exact characteristic-0 Sylvester resultant in Z[w] via Bareiss det + Newton interpolation."""
    m, n = len(P) - 1, len(Q) - 1
    assert m + n > 0
    deg_bound = n * max(map(len, P)) + m * max(map(len, Q)) - n - m

    def sample(x):
        pv = [p_val(a, x) for a in P]
        qv = [p_val(a, x) for a in Q]
        M = [[0] * i + pv + [0] * (n - i - 1) for i in range(n)]
        M += [[0] * i + qv + [0] * (m - i - 1) for i in range(m)]
        return bareiss_det(M)

    vals = [sample(x) for x in range(deg_bound + 1)]
    out, basis, fact = [], [1], 1
    for i in range(deg_bound + 1):
        assert vals[0] % fact == 0
        out = p_add(out, basis, vals[0] // fact)
        vals = [y - x for x, y in zip(vals, vals[1:])]
        basis = p_prod(basis, [-i, 1])
        fact *= i + 1
    assert all(p_val(out, x) == sample(x) for x in (-3, deg_bound + 2))
    return out


def exact_int_kernel(A):
    A = [r[:] for r in A]
    piv, basis = [], []
    for j in range(len(A[0])):
        k = len(piv)
        idx = next((i for i in range(k, len(A)) if A[i][j]), None)
        if idx is None:
            continue
        A[idx], A[k] = A[k], A[idx]
        for i, r in enumerate(A):
            if i != k and r[j]:
                A[i] = p_prim([A[k][j] * u - r[j] * v for u, v in zip(r, A[k])])
        piv.append(j)
    for j in range(len(A[0])):
        if j in piv:
            continue
        v = [0] * len(A[0])
        v[j] = math.lcm(*(A[i][p] for i, p in enumerate(piv)))
        for i, p in enumerate(piv):
            v[p] = -v[j] * A[i][j] // A[i][p]
        basis.append(p_prim(v))
    return basis


def exact_lll_reduce(B):
    """Exact rational Gram-Schmidt LLL (only selects candidates; all identities rechecked exactly)."""
    M = len(B)
    mu = [[Fraction(0)] * M for _ in range(M)]
    D = []

    def dot(a, b):
        return sum(x * y for x, y in zip(a, b))

    for i in range(M):
        for j in range(i):
            mu[i][j] = (dot(B[i], B[j]) - sum(mu[i][l] * mu[j][l] * D[l] for l in range(j))) / D[j]
        D.append(Fraction(dot(B[i], B[i])) - sum(mu[i][l] ** 2 * D[l] for l in range(i)))
    k = 1
    while k < M:
        for j in range(k - 1, -1, -1):
            q = round(mu[k][j])
            if q:
                B[k] = [x - q * y for x, y in zip(B[k], B[j])]
                for i in range(j):
                    mu[k][i] -= q * mu[j][i]
                mu[k][j] -= q
        a = mu[k][k - 1]
        b = D[k] + a * a * D[k - 1]
        if b >= Fraction(3, 4) * D[k - 1]:
            k += 1
            continue
        B[k], B[k - 1] = B[k - 1], B[k]
        mu[k][:k - 1], mu[k - 1][:k - 1] = mu[k - 1][:k - 1], mu[k][:k - 1]
        mu[k][k - 1] = a * D[k - 1] / b
        D[k], D[k - 1] = D[k] * D[k - 1] / b, b
        for i in range(k + 1, M):
            t = mu[i][k]
            mu[i][k] = mu[i][k - 1] - a * t
            mu[i][k - 1] = t + mu[k][k - 1] * mu[i][k]
        k = max(k - 1, 1)
    return sorted(map(p_prim, B), key=lambda a: sum(map(abs, a)))


def audit_n1_char0_sig(K: int, z: int, s: int, d: int, e: int):
    """
    Characteristic-0 exact resultant proof for primitive U^K + V^s = c^z (z+1 < K < 2z-1).
    Zero mod-p lifting! All 4 proof obligations checked exactly over Z / Q.
    """
    h = z - s
    L = K // 2
    delta = Fraction(2 * z - K, K)
    total = d * L * (1 + delta)
    R = (1 - Fraction(1, e)) * total
    cols = []
    for j in range(int(R / (delta * h)) + 1):
        a = j * h
        if a <= R:
            for b in range(a + 1):
                cols.append((j, [0] * (s * j + (b % 2)) + p_pow([1, 0, -1], b // 2)))
        else:
            u = int((R - delta * a) / (1 - delta))
            for b in range(u + 1):
                cols.append((j, [0] * (s * j + b) + p_prod(p_pow([1, 1], u - b), p_pow([1, -1], a - u))))
    A = []
    for i in range(d):
        divisor = p_pow([-1, 0, 1], (d - i) * L)
        rows = [p_rem([math.comb(j, i) * x for x in a], divisor) for j, a in cols]
        A.extend([[r[k] if k < len(r) else 0 for r in rows] for k in range(len(divisor) - 1)])
    V = exact_lll_reduce(exact_int_kernel(A))
    polys, G, degs = [], [], []
    for v in V:
        assert all(sum(x * y for x, y in zip(row, v)) == 0 for row in A)
        P = [[] for _ in range(cols[-1][0] + 1)]
        for coeff, (j, a) in zip(v, cols):
            P[j] = p_add(P[j], a, coeff)
        P = p_trim(P)
        assert P
        # Check Hasse derivative divisibility BEFORE stripping T factor
        for i in range(d):
            H = []
            for j, a in enumerate(P):
                H = p_add(H, a, math.comb(j, i))
            assert not p_rem(H, p_pow([-1, 0, 1], (d - i) * L))
        while not P[0]:
            P.pop(0)  # Valid since T = c^z / V^s > 1 != 0
        for Q in polys:
            if len(P) == len(Q) == 1:
                continue
            r = p_strip_trivial(char0_resultant(P, Q))
            if r:
                degs.append(len(r) - 1)
                G = p_gcd(G, r)
            if len(G) == 1:
                break
        polys.append(P)
        if len(G) == 1:
            break
    assert len(G) == 1, f"Non-constant gcd over Q for {(K, z, s)}: degs={degs}"
    N = max(sum(map(abs, v)) for v in V[:len(polys)])
    gap = total - R
    exp_ = Fraction(2 * d * L, K)
    b = math.lcm(gap.denominator, exp_.denominator, R.denominator)
    left = (5 ** h - 1) ** int(exp_ * b)
    right = (N ** b) * (2 ** int(R * b)) * (5 ** (h * int(exp_ * b)))
    C = 1
    while (C ** int(gap * b)) * left <= right:
        C *= 2
    return C, len(polys), degs, N


def scan_n1_exact(K: int, z: int, s: int, c_max: int):
    """Exact 2^z-cleared integer binary search for primitive U^K + V^s = c^z, c <= c_max."""
    assert z < K < 2 * z and 2 * s < K
    deg = 2 * z - K
    for g in (1, 2):
        R = math.isqrt((2 * c_max) // g)
        B = floor_kth_root((R ** deg) // (g ** (K - z)), K)
        for b in range(1, B + 1, 3 - g):
            bb = b * b
            const = ((g * b) ** K) * (1 << z)

            def f(r: int) -> int:
                return (g * (r * r + bb)) ** z - const * (r ** K) - ((g * (r * r - bb)) ** s) * (1 << (z - s))

            start = math.isqrt((K * bb) // min(deg, K - 2 * s)) + 1
            if (g ** (K - z)) * (b ** K) < start ** deg:
                for r in range(b + 1, min(start, R + 1)):
                    assert f(r) != 0, f"PRIM SOL {(K, z, s, g, b, r)}"
            if start > R:
                continue
            lo, hi = start - 1, R + 1
            while hi - lo > 1:
                r = (lo + hi) // 2
                y = f(r)
                assert y != 0, f"PRIM SOL {(K, z, s, g, b, r)}"
                if y < 0:
                    lo = r
                else:
                    hi = r


def scan_scaled_box_by_c(c_max: int, zs, ss, K_list=None):
    cnt = 0
    for a, b, c in gen_primitive_triples(c_max):
        cnt += 1
        for z in zs:
            cz = c ** z
            s_iter = ss if ss is not None else range(1, z)
            for s in s_iter:
                if s >= z:
                    continue
                for U, V in ((a, b), (b, a)):
                    for V1 in get_divs(V):
                        if V1 < 2:
                            continue
                        V2 = V // V1
                        if math.gcd(V1, V2) != 1:
                            continue
                        n = is_exact_int_power(V1 ** s, z - s)
                        if n < 2:
                            continue
                        rem = cz - V2 ** s
                        if rem <= 0:
                            continue
                        if K_list is not None:
                            for K in K_list:
                                assert (U ** K) * (n ** (K - z)) != rem
                        else:
                            cur = (U ** (z + 1)) * n
                            mult = U * n
                            while cur < rem:
                                cur *= mult
                            assert cur != rem
    return cnt


def scan_by_n_s0_exact(K: int, z: int, s: int, n_lo: int, n_hi: int, c_max: int):
    """
    HARDENED exact scan for U^K n^(K-z) + V2^s = c^z, V1^s = n^(z-s), n in [n_lo, n_hi], c <= c_max.
    Clears 2^z in f(r) so even non-integral g=1 midpoints evaluate the EXACT continuous function!
    """
    assert 2 * s < K < 2 * z, f"Requires 2s < K < 2z, got {(K, z, s)}"
    deg = 2 * z - K
    checked = 0
    for n in range(n_lo, n_hi + 1):
        V1s = n ** (z - s)
        V1 = is_exact_int_power(V1s, s)
        if V1 == 0:
            continue
        for g in (1, 2):
            R = math.isqrt((2 * c_max) // g) + 1
            scale = (n * g) ** (K - z)
            B = floor_kth_root((R ** deg) // scale, K)
            for s0 in range(1, B + 1, 3 - g):
                bb = s0 * s0
                const = ((g * s0 * n) ** K) * (1 << z) // (n ** s)

                def f(rv: int) -> int:
                    return V1s * ((g * (rv * rv + bb)) ** z) - const * (rv ** K) - (1 << (z - s)) * ((g * (rv * rv - bb)) ** s)

                # Exact analytic bracket for r: scale * s0^K < r^deg < (5/4) * 2^z * scale * s0^K
                base_rhs = scale * (s0 ** K)
                r_lo = max(s0 + 1, floor_kth_root(base_rhs, deg))
                r_hi = min(R, ceil_kth_root((5 * (1 << z) * base_rhs + 3) // 4, deg))
                if r_lo > r_hi:
                    continue
                start = math.isqrt((K * bb) // min(deg, K - 2 * s)) + 1
                if r_lo < start:
                    for rv in range(r_lo, min(r_hi + 1, start)):
                        checked += 1
                        assert f(rv) != 0, f"SCALED SOL {(K, z, s, n, g, s0, rv)}"
                lo = max(r_lo, start) - 1
                hi = r_hi + 1
                if lo + 1 < hi:
                    while hi - lo > 1:
                        mid = (lo + hi) // 2
                        y = f(mid)
                        checked += 1
                        assert y != 0, f"SCALED SOL {(K, z, s, n, g, s0, mid)}"
                        if y < 0:
                            lo = mid
                        else:
                            hi = mid
    return checked


def scan_floor_exact(K: int, z: int, s: int, c_max: int):
    """Exact scan for K = z+1, V1 = n or sqrt(n), where n*V2^s < (4/5)c^z so n = c^z // U^K."""
    assert K == z + 1
    checked = 0
    for a, b, c in gen_primitive_triples(c_max):
        cz = c ** z
        for U, V in ((a, b), (b, a)):
            n, rem = divmod(cz, U ** K)
            if n < 2 or n > V * V:
                continue
            V1 = is_exact_int_power(n ** (z - s), s)
            if V1 == 0 or V % V1 != 0:
                continue
            V2 = V // V1
            if math.gcd(V1, V2) != 0 and math.gcd(V1, V2) == 1:
                checked += 1
                assert rem != V2 ** s, f"FLOOR SOL {(K, z, s, U, V, c, n)}"
    return checked


def scan_763_high_lam(c_max: int):
    checked = 0
    for g in (1, 2):
        R = math.isqrt((2 * c_max) // g)
        for r in range(2, R + 1):
            if g == 1 and (r & 1) == 0:
                continue
            B = min(r - 1, floor_kth_root((2 * (r ** 8)) // (g ** 3), 14))
            r2 = r * r
            for s0 in range(1 if g == 1 else 1 + (r & 1), B + 1, 2):
                if math.gcd(r, s0) != 1:
                    continue
                c = (g * (r2 + s0 * s0)) // 2
                if c > c_max:
                    continue
                U, V = g * r * s0, (g * (r2 - s0 * s0)) // 2
                n, rem = divmod(c ** 6, U ** 7)
                if n >= 2 and V % n == 0 and math.gcd(n, V // n) == 1:
                    checked += 1
                    assert rem != (V // n) ** 3, f"SOL (7,6,3) {(U, V, c, n)}"
    return checked


def scan_X_range(K: int, z: int, s: int, X_max: int):
    """Exact full-range [1, X-1] binary search (ZERO float heuristics)."""
    checked = 0
    for X in range(3, X_max + 1):
        X2 = X * X
        XK = X ** K

        def h(D: int) -> int:
            return (X2 + D * D) ** z - ((2 * D) ** (z - s)) * ((X2 - D * D) ** s) - ((2 * D) ** z) * XK

        lo, hi = 1, X - 1
        while hi - lo > 1:
            mid = (lo + hi) // 2
            y = h(mid)
            checked += 1
            if (X2 + mid * mid) % (2 * mid) == 0:
                assert y != 0, f"NON-TRIVIAL SOL {(K, z, s, X, mid)}"
            if y > 0:
                lo = mid
            else:
                hi = mid
        for D in (lo, hi):
            checked += 1
            if (X2 + D * D) % (2 * D) == 0:
                assert h(D) != 0, f"NON-TRIVIAL SOL {(K, z, s, X, D)}"
    return checked


# =============================================================================
# 3. Rouché–Cauchy 2-Polynomial Runge Engine + JSON Certificate Exporter
# =============================================================================

def mp_lll(B, delta=0.99, dps=180):
    mp.mp.dps = dps
    B = [list(r) for r in B]
    n = len(B)
    m = len(B[0])
    U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]

    def gs():
        Bs, mu, Bn = [], [[mp.mpf(0)] * n for _ in range(n)], [mp.mpf(0)] * n
        for i in range(n):
            v = [mp.mpf(x) for x in B[i]]
            for j in range(i):
                if Bn[j] > 0:
                    mu[i][j] = mp.fsum(v[k] * Bs[j][k] for k in range(m)) / Bn[j]
                    for k in range(m):
                        v[k] -= mu[i][j] * Bs[j][k]
            Bs.append(v)
            Bn[i] = mp.fsum(x * x for x in v)
        return Bs, mu, Bn

    Bs, mu, Bn = gs()
    k = 1
    while k < n:
        ch = False
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > 0.5:
                q = int(mp.nint(mu[k][j]))
                if q != 0:
                    for c in range(m):
                        B[k][c] -= q * B[j][c]
                    for c in range(n):
                        U[k][c] -= q * U[j][c]
                    ch = True
        if ch:
            Bs, mu, Bn = gs()
        if Bn[k] >= (mp.mpf(delta) - mu[k][k - 1] ** 2) * Bn[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            U[k], U[k - 1] = U[k - 1], U[k]
            Bs, mu, Bn = gs()
            k = max(k - 1, 1)
    mp.mp.dps = 60
    return B, U


def compute_v_series(K: int, z: int, s: int, N_terms: int):
    a_exp = 2 * (K - z)
    b_exp = K * (z - s)

    def mul(A, B, L):
        res = [Fraction(0)] * L
        for i, a in enumerate(A):
            if not a:
                continue
            for j in range(min(len(B), L - i)):
                if B[j]:
                    res[i + j] += a * B[j]
        return res

    def pow_s(A, e, L):
        res = [Fraction(0)] * L
        res[0] = Fraction(1)
        base = A[:L]
        while e > 0:
            if e & 1:
                res = mul(res, base, L)
            e >>= 1
            if e:
                base = mul(base, base, L)
        return res

    def shift(A, sh, L):
        res = [Fraction(0)] * L
        for i in range(min(len(A), L - sh)):
            res[i + sh] = A[i]
        return res

    def add(A, B, sign=1):
        return [A[i] + sign * B[i] for i in range(len(A))]

    v = [Fraction(1)]
    cur = 1
    while cur < N_terms:
        nxt = min(N_terms, 2 * cur)
        v_pad = v + [Fraction(0)] * (nxt - len(v))
        tv2 = [x * Fraction(1, 4) for x in shift(mul(v_pad, v_pad, nxt), a_exp, nxt)]
        one_p = [Fraction(1)] + [Fraction(0)] * (nxt - 1)
        t1 = pow_s(add(one_p, tv2, 1), z, nxt)
        t2 = pow_s(v_pad, z, nxt)
        t3 = (
            mul(shift(pow_s(v_pad, z - s, nxt), b_exp, nxt), pow_s(add(one_p, tv2, -1), s, nxt), nxt)
            if b_exp < nxt else [Fraction(0)] * nxt
        )
        G = add(add(t1, t2, -1), t3, -1)
        dp = nxt - cur
        v_d = v_pad[:dp]
        tv2_d = [x * Fraction(1, 4) for x in shift(mul(v_d, v_d, dp), a_exp, dp)]
        one_d = [Fraction(1)] + [Fraction(0)] * (dp - 1)
        Gv = add(
            mul(pow_s(add(one_d, tv2_d, 1), z - 1, dp), shift([Fraction(z, 2) * x for x in v_d], a_exp, dp), dp),
            [z * x for x in pow_s(v_d, z - 1, dp)], -1,
        )
        if b_exp < dp:
            g3a = shift(mul([(z - s) * x for x in pow_s(v_d, z - s - 1, dp)], pow_s(add(one_d, tv2_d, -1), s, dp), dp), b_exp, dp)
            g3b = shift(mul([Fraction(s, 2) * x for x in pow_s(v_d, z - s + 1, dp)], pow_s(add(one_d, tv2_d, -1), s - 1, dp), dp), b_exp + a_exp, dp)
            Gv = add(Gv, add(g3a, g3b, -1), -1)
        delta = [Fraction(0)] * dp
        inv0 = Fraction(1) / Gv[0]
        for k in range(dp):
            val = G[cur + k]
            for j in range(1, k + 1):
                val -= Gv[j] * delta[k - j]
            delta[k] = val * inv0
        v = v_pad[:cur] + [v_pad[cur + k] - delta[k] for k in range(dp)]
        cur = nxt
    return v


def iv_rouche_radius(K: int, z: int, s: int, dv_frac=Fraction(1, 4), n_seg: int = 256):
    dv_iv = iv_from_frac(dv_frac)
    two_pi_iv = iv_rat(2) * mp.iv.pi
    m0_lo = None
    for k in range(n_seg):
        th_iv = mp.iv.mpf([iv_rat(k, n_seg).a, iv_rat(k + 1, n_seg).b]) * two_pi_iv
        v_iv = mp.iv.mpc(iv_rat(1) + dv_iv * mp.iv.cos(th_iv), dv_iv * mp.iv.sin(th_iv))
        diff = iv_rat(1) - iv_mpc_pow_nat(v_iv, z)
        norm_lo = iv_sqrt_pos(diff.real ** 2 + diff.imag ** 2).a
        if m0_lo is None or norm_lo < m0_lo:
            m0_lo = norm_lo
    op_dv = iv_rat(1) + dv_iv
    op_dv2 = op_dv ** 2
    lo, hi = 0, 999
    while lo < hi:
        mid = (lo + hi + 1) // 2
        rho_iv = iv_rat(mid, 1000)
        q_iv = iv_rat(1, 4) * (rho_iv ** (2 * (K - z))) * op_dv2
        eps1 = ((iv_rat(1) + q_iv) ** z) - iv_rat(1)
        eps2 = (rho_iv ** (K * (z - s))) * (op_dv ** (z - s)) * ((iv_rat(1) + q_iv) ** s)
        if (eps1 + eps2).b < m0_lo:
            lo = mid
        else:
            hi = mid - 1
    assert lo >= 100
    return Fraction(lo, 1000), m0_lo


def iv_check_C1(K: int, z: int, s: int, t0_iv, dv_frac=Fraction(1, 4)):
    t_range = mp.iv.mpf([mp.mpf(0), t0_iv.b])
    t2 = t_range ** (2 * (K - z))
    tb = t_range ** (K * (z - s))

    def eval_G(v_frac):
        v_iv = iv_from_frac(v_frac)
        tv2 = iv_rat(1, 4) * t2 * (v_iv ** 2)
        return ((iv_rat(1) + tv2) ** z) - (v_iv ** z) - tb * (v_iv ** (z - s)) * ((iv_rat(1) - tv2) ** s)

    assert eval_G(Fraction(1) - dv_frac).a > 0 and eval_G(Fraction(1) + dv_frac).b < 0


def iv_certify_C4(coeffs1, coeffs2, M1_iv, M2_iv, rho_iv, t0_iv, R: int):
    c1_iv = [iv_from_frac(x) for x in coeffs1]
    c2_iv = [iv_from_frac(x) for x in coeffs2]
    r1 = next(i + 1 for i, x in enumerate(coeffs1) if x != 0)
    c1_lead_iv = abs(c1_iv[r1 - 1])
    c1_rest_iv = [abs(x) for x in c1_iv[r1:]]

    def check_dom(t_val_mpf) -> bool:
        t_pos = mp.iv.mpf([mp.mpf(0), t_val_mpf])
        rest_acc, tp = mp.iv.mpf(0), t_pos
        for ca in c1_rest_iv:
            rest_acc += ca * tp
            tp *= t_pos
        ratio = t_pos / rho_iv
        tail_div = M1_iv * (ratio ** (R + 1 - r1)) / ((rho_iv ** r1) * (iv_rat(1) - ratio))
        return (rest_acc + tail_div).b < c1_lead_iv.a

    lo_t, hi_t = mp.mpf(0), mp.mpf(t0_iv.b)
    for _ in range(80):
        mid = (lo_t + hi_t) / mp.mpf(2)
        if mid == 0:
            break
        if check_dom(mid):
            lo_t = mid
        else:
            hi_t = mid
    assert lo_t > 0 and check_dom(lo_t)
    if lo_t >= t0_iv.b:
        return lo_t, 0

    def eval_iv(c_list, M_iv, t_iv):
        t_hi = mp.iv.mpf(t_iv.b)
        ratio = t_hi / rho_iv
        tail_b = (M_iv * (ratio ** (R + 1)) / (iv_rat(1) - ratio)).b
        acc, tp = mp.iv.mpf(0), t_iv
        for coef in c_list:
            acc += coef * tp
            tp *= t_iv
        return acc + mp.iv.mpf([-tail_b, tail_b])

    stack = [(lo_t, mp.mpf(t0_iv.b))]
    n_iv = 0
    while stack:
        a, b = stack.pop()
        t_iv = mp.iv.mpf([a, b])
        if mp.mpf(0) not in eval_iv(c1_iv, M1_iv, t_iv):
            n_iv += 1
            continue
        if mp.mpf(0) not in eval_iv(c2_iv, M2_iv, t_iv):
            n_iv += 1
            continue
        if b - a <= mp.mpf("1e-18") or n_iv >= 50000:
            return None
        mid = (a + b) / mp.mpf(2)
        stack.append((a, mid))
        stack.append((mid, b))
    return lo_t, n_iv


def certify_runge_pair_iv(K: int, z: int, s: int, W_extra: int, logXt: int, R: int):
    t0_wall = time.time()
    step_d = 2 * z - K
    W0 = K
    for W in range(K, 5 * z * z):
        cnt = (sum((W - step_d * c) // z + 1 for c in range(W // step_d + 1))
               + sum((W - K * a) // z + 1 for a in range(1, min(z, W // K + 1))))
        if cnt > W + 1:
            W0 = W
            break
    W_max = W0 + W_extra
    mons = [(0, b, c) for c in range(W_max // step_d + 1)
            for b in range((W_max - step_d * c) // z + 1)]
    mons += [(a, b, 0) for a in range(1, min(z, W_max // K + 1))
             for b in range((W_max - K * a) // z + 1)]
    n_mon = len(mons)
    L = W_max + R + 2
    v = compute_v_series(K, z, s, L)

    def mul(A, B):
        res = [Fraction(0)] * L
        for i, a in enumerate(A):
            if not a:
                continue
            for j in range(L - i):
                if B[j]:
                    res[i + j] += a * B[j]
        return res

    def inv_s(A):
        res = [Fraction(0)] * L
        inv0 = Fraction(1) / A[0]
        res[0] = inv0
        for k in range(1, L):
            res[k] = -sum(A[j] * res[k - j] for j in range(1, k + 1) if A[j]) * inv0
        return res

    a_exp = 2 * (K - z)
    v2 = mul(v, v)
    num = [Fraction(1)] + [Fraction(0)] * (L - 1)
    for k in range(L - a_exp):
        num[k + a_exp] += v2[k] * Fraction(1, 4)
    w_ser = mul(num, inv_s(v))
    d_ser = [x * Fraction(1, 2) for x in v]
    dpows = [[Fraction(1)] + [Fraction(0)] * (L - 1)]
    for _ in range(max(m[2] for m in mons)):
        dpows.append(mul(dpows[-1], d_ser))
    wpows = [[Fraction(1)] + [Fraction(0)] * (L - 1)]
    for _ in range(max(m[0] for m in mons)):
        wpows.append(mul(wpows[-1], w_ser))

    rows_q = []
    for m in range(W_max, -1, -1):
        row = []
        for (a, b, c) in mons:
            idx = K * a + z * b + step_d * c - m
            f = (wpows[a] if a > 0 else dpows[c])[idx] if 0 <= idx < L else Fraction(0)
            row.append(QQ(f.numerator, f.denominator))
        rows_q.append(row)
    ns_q = DomainMatrix(rows_q, (W_max + 1, n_mon), QQ).nullspace().to_Matrix().tolist()
    d_ns = len(ns_q)
    B_int = []
    for row in ns_q:
        ld = math.lcm(*(int(sp.denom(x)) for x in row))
        ivec = [int(x * ld) for x in row]
        B_int.append(p_prim(ivec))
    B_dm = DomainMatrix([[ZZ(x) for x in r] for r in B_int], (d_ns, n_mon), ZZ)
    H_col = dm_hnf(B_dm)
    H_q = DomainMatrix([[QQ(int(x)) for x in r] for r in H_col.to_Matrix().tolist()], (d_ns, d_ns), QQ)
    B_q = DomainMatrix([[QQ(x) for x in r] for r in B_int], (d_ns, n_mon), QQ)
    sat_q = (H_q.inv() * B_q).to_Matrix().tolist()
    ker_basis = [[int(x) for x in r] for r in sat_q]
    assert all(sp.denom(x) == 1 for r in sat_q for x in r)

    R_opt = 28 if W_max >= 35 else 24
    t_vals = []
    for vec in ker_basis:
        tv = []
        for r in range(1, R_opt + 1):
            val = Fraction(0)
            for coef, (a, b, c) in zip(vec, mons):
                if coef:
                    idx = K * a + z * b + step_d * c + r
                    if 0 <= idx < L:
                        val += coef * (wpows[a] if a > 0 else dpows[c])[idx]
            tv.append(val)
        t_vals.append(tv)
    base_pow = int(math.ceil(R_opt * logXt / z)) + 20
    lat2 = []
    for i in range(d_ns):
        row = []
        for r in range(1, R_opt + 1):
            exp10 = base_pow - r * logXt / z
            e_int = int(math.floor(exp10))
            sc = int(round(10 ** (exp10 - e_int) * 10 ** 6)) * (10 ** (e_int - 6)) if e_int >= 6 else int(round(10 ** exp10))
            val_f = t_vals[i][r - 1] * sc
            row.append(val_f.numerator // val_f.denominator)
        row += [1 if i == j else 0 for j in range(d_ns)]
        lat2.append(row)
    _, U = mp_lll(lat2, delta=0.99, dps=200 if W_max >= 35 else 150)

    dv_frac = Fraction(1, 4)
    rho_frac, m0_lo = iv_rouche_radius(K, z, s, dv_frac, n_seg=256)
    rho_iv = iv_from_frac(rho_frac)
    dv_iv = iv_from_frac(dv_frac)
    d_bd_iv = (iv_rat(1) + dv_iv) / iv_rat(2)
    w_bd_iv = (iv_rat(1) + iv_rat(1, 4) * (rho_iv ** (2 * (K - z))) * ((iv_rat(1) + dv_iv) ** 2)) / (iv_rat(1) - dv_iv)

    cands = []
    cand_vecs = [[sum(trow[i] * ker_basis[i][j] for i in range(d_ns)) for j in range(n_mon)] for trow in U]
    cand_vecs.extend(ker_basis)
    for ivec in cand_vecs:
        ivec = p_prim(ivec)
        if not any(ivec):
            continue
        c_frac = []
        for r in range(1, R + 1):
            val = Fraction(0)
            for coef, (a, b, c) in zip(ivec, mons):
                if coef:
                    idx = K * a + z * b + step_d * c + r
                    if 0 <= idx < L:
                        val += coef * (wpows[a] if a > 0 else dpows[c])[idx]
            c_frac.append(val)
        if all(x == 0 for x in c_frac):
            continue
        c_abs_iv = [abs(iv_from_frac(x)) for x in c_frac]
        M_P_iv = mp.iv.mpf(0)
        for coef, (a, b, c) in zip(ivec, mons):
            if coef:
                M_P_iv += mp.iv.mpf(abs(coef)) * (rho_iv ** (-(K * a + z * b + step_d * c))) * (w_bd_iv ** a) * (d_bd_iv ** c)
        for m in range(W_max, -1, -1):
            val = Fraction(0)
            for coef, (a, b, c) in zip(ivec, mons):
                if coef:
                    idx = K * a + z * b + step_d * c - m
                    if 0 <= idx < L:
                        val += coef * (wpows[a] if a > 0 else dpows[c])[idx]
            assert val == 0
        lo_x = mp.mpf(mp.iv.log(iv_rat(5)).a)
        hi_x = mp.mpf(100)
        for _ in range(70):
            mid = (lo_x + hi_x) / mp.mpf(2)
            t0_iv = mp.iv.exp(-mp.iv.mpf(mid) / iv_rat(z))
            if t0_iv.b >= (iv_rat(98, 100) * rho_iv).a:
                lo_x = mid
                continue
            ratio = t0_iv / rho_iv
            tail_iv = M_P_iv * (ratio ** (R + 1)) / (iv_rat(1) - ratio)
            sum_iv, tp = mp.iv.mpf(0), t0_iv
            for ca in c_abs_iv:
                sum_iv += ca * tp
                tp *= t0_iv
            if (sum_iv + tail_iv).b < iv_rat(99, 100).a:
                hi_x = mid
            else:
                lo_x = mid
        cands.append((hi_x, ivec, c_frac, M_P_iv))

    cands.sort(key=lambda x: x[0])
    top_k = min(len(cands), 8)
    pairs = sorted(((max(cands[i][0], cands[j][0]), i, j) for i in range(top_k) for j in range(i + 1, top_k)), key=lambda x: x[0])
    chosen = None
    for logX0_mpf, i, j in pairs:
        s0, s1 = cands[i], cands[j]
        t0_iv = mp.iv.exp(-mp.iv.mpf(logX0_mpf) / iv_rat(z))
        iv_check_C1(K, z, s, t0_iv, dv_frac)
        ratio = t0_iv / rho_iv
        tail0_iv = s0[3] * (ratio ** (R + 1)) / (iv_rat(1) - ratio)
        tail1_iv = s1[3] * (ratio ** (R + 1)) / (iv_rat(1) - ratio)
        if tail0_iv.b >= mp.mpf("0.99") or tail1_iv.b >= mp.mpf("0.99"):
            continue
        for s_item in (s0, s1):
            sum_iv, tp = mp.iv.mpf(0), t0_iv
            for x in s_item[2]:
                sum_iv += abs(iv_from_frac(x)) * tp
                tp *= t0_iv
            t_iv = s_item[3] * (ratio ** (R + 1)) / (iv_rat(1) - ratio)
            assert (sum_iv + t_iv).b < mp.mpf(1)
        res_iv = iv_certify_C4(s0[2], s1[2], s0[3], s1[3], rho_iv, t0_iv, R)
        if res_iv is not None:
            t1_mpf, n_iv = res_iv
            chosen = (logX0_mpf, t0_iv, tail0_iv.b, tail1_iv.b, t1_mpf, n_iv, s0[1], s1[1])
            break
    assert chosen is not None, f"No pair passed (C1)-(C4) for {(K, z, s)}"
    logX0_mpf, t0_iv, tail0_b, tail1_b, t1_mpf, n_iv, p1, p2 = chosen
    return {
        "K": K, "z": z, "s": s, "W": W_max, "d": d_ns, "R": R,
        "rho_num": rho_frac.numerator, "rho_den": rho_frac.denominator,
        "m0_lo": float(m0_lo), "m0_lo_str": mp.nstr(m0_lo, 50),
        "logX0": logX0_mpf, "logX0_str": mp.nstr(logX0_mpf, 50),
        "X0_ceil": iv_safe_int_ub(mp.iv.exp(mp.iv.mpf(logX0_mpf))),
        "t0_str": mp.nstr(t0_iv.b, 50), "t1_str": mp.nstr(t1_mpf, 50),
        "tails": [float(tail0_b), float(tail1_b)],
        "t1": float(t1_mpf), "n_iv": n_iv, "dt": time.time() - t0_wall,
        "mons": [list(m) for m in mons],
        "P1_coeffs": [str(x) for x in p1],
        "P2_coeffs": [str(x) for x in p2],
    }


# =============================================================================
# 4. Complete Test Suites 1–4
# =============================================================================

def suite1_constants_and_asymptotics():
    t0 = time.time()
    print("[Suite 1] Verbatim Lean constants & uniform z -> infinity proofs (mp.iv.dps=50):")
    q4 = iv_rat(4)
    for M, sh_v, lo_v in [
        (4, Fraction(22362, 100000), Fraction(8986, 100000)),
        (5, Fraction(25609, 100000), Fraction(11453, 100000)),
        (7, Fraction(28297, 100000), Fraction(13496, 100000)),
        (11, Fraction(29906, 100000), Fraction(14718, 100000)),
    ]:
        assert iv_r_q(q4, SIG_S_IV, M).a >= iv_from_frac(sh_v).a
        assert iv_r_q(q4, SIG_L_IV, M).a >= iv_from_frac(lo_v).a
    assert iv_oh_hex(q4).b <= iv_rat(2333, 1000).a
    assert (iv_rat(9) + TWO_THIRD_IV * LOG2_IV).b < (LOG2_IV + iv_rat(10)).a

    q_six = iv_rat(31, 8)
    exp6 = LOG3_IV / iv_rat(2) + iv_max0(mp.iv.log(iv_rat(6)) + iv_budget(q_six)) + LOG3_IV / iv_rat(2) + LOG2_IV
    D3 = iv_rat(2, 3)
    j6_3 = min((TWO_THIRD_IV * D3).a, ((iv_score(q_six, SIG_S_IV, D3) + iv_score(q_six, SIG_L_IV, D3)) / iv_rat(2)).a)
    assert exp6.b <= iv_rat(3002, 1000).a and j6_3 >= iv_rat(40026, 100000).a

    q_four = iv_rat(21, 8)
    exp4 = LOG2_IV + iv_max0(mp.iv.log(iv_rat(4)) + iv_budget(q_four)) + LOG2_IV
    D4 = iv_rat(3, 4)
    j4_4 = min((iv_rat(5, 6) * D4).a, ((iv_score(q_four, iv_rat(0), D4) + iv_score(q_four, LOG2_IV / iv_rat(2), D4)) / iv_rat(2)).a)
    assert exp4.b <= iv_rat(2020, 1000).a and j4_4 >= iv_rat(54638, 100000).a

    # Uniform z -> infinity proofs (n = 1)
    q_u = iv_rat(38, 10)
    for label, z0, loss_frac, eps_half in [
        ("n=1, s=1, z>=19", 19, Fraction(2, 3), False),
        ("n=1, s=2, z>=18", 18, Fraction(1, 3), False),
        ("n=1, s>=3, z>=18", 18, Fraction(0, 1), False),
        ("n=1, s>=z, z>=18", 18, Fraction(0, 1), True),
    ]:
        rA_lo = iv_r_q(q_u, SIG_S_IV, z0 if eps_half else z0 + 1).a
        rJ_lo = iv_r_q(q_u, SIG_L_IV, z0).a
        rA_inf_hi = iv_r_q(q_u, SIG_S_IV, None).b
        if eps_half:
            eps_log = LOG2_IV
        elif loss_frac == Fraction(2, 3):
            eps_log = -mp.iv.log(iv_rat(1) - iv_rat(1, 5 ** (z0 - 1)))
        elif loss_frac == Fraction(1, 3):
            eps_log = -mp.iv.log(iv_rat(1) - iv_rat(1, 5 ** (z0 - 2)))
        else:
            eps_log = -mp.iv.log(iv_rat(1) - iv_rat(1, 5))
        rhs_hi = (iv_oh_hex(q_u) + mp.iv.mpf(rA_inf_hi) * eps_log).b
        loss_iv = iv_from_frac(loss_frac)
        sl1_lo = (mp.iv.mpf(rA_lo) + mp.iv.mpf(rJ_lo) - ONE_THIRD_IV) * iv_rat(z0) - loss_iv
        sl2_lo = (mp.iv.mpf(rA_lo) + mp.iv.mpf(rJ_lo)) * iv_rat(z0) - loss_iv
        assert sl1_lo.a > 0 and sl2_lo.a > 0
        lc_unif = max((mp.iv.mpf(rhs_hi) / sl1_lo).b, min(((iv_rat(10) + mp.iv.mpf(rhs_hi)) / sl2_lo).b, iv_rat(30, z0).b))
        assert lc_unif < LOG5_IV.a
        print(f"    {label:18s}: log c <= {float(lc_unif):.4f} < log 5")

    # Uniform z -> infinity proof (n >= 2): EXPLICITLY verify score(3.8, SIG_L, 1) < 1/2 <= 1 - 2/m!
    sc_L1 = iv_score(q_u, SIG_L_IV, iv_rat(1))
    assert sc_L1.b < iv_rat(1, 2).a, f"Expected score < 1/2, got {sc_L1}"
    rL_inf = iv_r_q(q_u, SIG_L_IV, None)
    rL_4 = iv_r_q(q_u, SIG_L_IV, 4)
    a1_unif_b = max((rL_inf + iv_rat(1, 2)).b, (iv_rat(2) * rL_inf).b, (iv_rat(3) * rL_inf).b, (iv_rat(4) * (rL_inf - rL_4)).b)
    loss_unif_iv = mp.iv.mpf([mp.mpf(0), max(a1_unif_b, TWO_THIRD_IV.b)])
    rA_lo_u = iv_r_q(q_u, SIG_S_IV, 19).a
    rJ_lo_u = iv_r_q(q_u, SIG_L_IV, 20).a
    rhs_u = (iv_oh_hex(q_u) + rL_inf * LOG54_IV).b
    sl1_u = (mp.iv.mpf(rA_lo_u) + mp.iv.mpf(rJ_lo_u) - ONE_THIRD_IV) * iv_rat(19) - loss_unif_iv
    sl2_u = (mp.iv.mpf(rA_lo_u) + mp.iv.mpf(rJ_lo_u)) * iv_rat(19) - loss_unif_iv
    lc_u19 = max((mp.iv.mpf(rhs_u) / sl1_u).b, min(((iv_rat(10) + mp.iv.mpf(rhs_u)) / sl2_u).b, iv_rat(30, 19).b))
    assert lc_u19 < LOG5_IV.a
    lc_18_exact = max(iv_hex_logc_bound(18, s, list(range(19, 36))) for s in range(1, 18))
    assert lc_18_exact < LOG5_IV.a
    print(f"    n>=2 (score={float(sc_L1.b):.4f}<0.5, a1_unif<={float(a1_unif_b):.4f}): z=18 log c<={float(lc_18_exact):.4f}, ALL z>=19 log c<={float(lc_u19):.4f} < log 5")
    print(f"  PASSED Suite 1 ({time.time()-t0:.2f}s)")


def suite2_n1_complete():
    t0 = time.time()
    print("[Suite 2] COMPLETE n = 1 verification (char-0 exact resultants + ALL finite boxes):")
    # 1. §53.1 + 11 K=z+1 cases (3 <= z <= 8, c <= 7,168 -> 1,143 triples)
    cnt = 0
    for U, V, c in gen_primitive_triples(7168):
        cnt += 1
        for z in range(3, 9):
            T = c ** z
            powers = set()
            A = U
            while A < T:
                powers.add(A)
                A *= U
            A = V
            while A < T:
                assert T - A not in powers, f"PRIM SOL {(U, V, c, z)}"
                A *= V
    assert cnt == 1143
    print(f"    §53.1 + 11 (K=z+1) box c<=7,168: {cnt:,} triples (ALL 3<=z<=8, ALL x,y), 0 sols")

    # 2. Lemma 2.1: 5 (K=2z-1, s=1) cases in 3<=z<=7 plus (15,8,1)
    cnt_l21 = 0
    for z in range(3, 9):
        K = 2 * z - 1
        brB = iv_rat(2 * z) ** iv_rat(2 * z - 1, 2 * z - 3)
        brA = (iv_rat(z) / LOG2_IV) ** iv_rat(2 * z - 1, 4 * z - 4)
        assert brA.b < brB.a
        r_max = iv_safe_int_ub(brB)
        for r in range(2, r_max + 1):
            for s0 in range(1, r):
                if math.gcd(r, s0) != 1:
                    continue
                if ((r - s0) & 1) == 0:
                    U, V, c = r * s0, (r * r - s0 * s0) // 2, (r * r + s0 * s0) // 2
                else:
                    U, V, c = 2 * r * s0, r * r - s0 * s0, r * r + s0 * s0
                cnt_l21 += 1
                assert U ** K + V != c ** z
    print(f"    Lemma 2.1 (K=2z-1, s=1, 3<=z<=8): {cnt_l21:,} pairs, 0 sols")

    # 3. ALL 17 intermediate signatures (z+1 < K < 2z-1, 3<=z<=7): 100% char-0 exact resultant!
    small33 = {(K, z, s) for z in range(3, 8) for s in range(1, z // 2 + 1) for K in range(z + 1, 2 * (z - s) + 2)}
    assert len(small33) == 33
    cases17 = [
        (9, 7, 1, 3, 14), (7, 5, 1, 2, 8), (8, 6, 1, 2, 8), (6, 4, 1, 2, 6),
        (8, 5, 1, 2, 6), (9, 6, 2, 2, 8), (10, 7, 2, 2, 8), (9, 6, 1, 2, 6),
        (10, 6, 1, 2, 6), (10, 7, 1, 2, 8), (11, 7, 1, 2, 6), (12, 7, 1, 2, 12),
        (11, 7, 2, 2, 6), (7, 5, 2, 2, 6), (8, 6, 2, 2, 5), (9, 7, 2, 2, 15),
        (9, 7, 3, 2, 8),
    ]
    assert {t[:3] for t in cases17} == {(K, z, s) for K, z, s in small33 if z + 1 < K < 2 * z - 1}
    for K, z, s, d, e in cases17:
        C, npoly, degs, _ = audit_n1_char0_sig(K, z, s, d, e)
        scan_n1_exact(K, z, s, C)
        print(f"    char0 ({K:2d},{z},{s}): polys={npoly}, degs={degs}, gcd=1, c<{C} -> 0 sols", flush=True)

    # 4. ALL n = 1 Global.hex finite boxes — certified AND actually scanned!
    hex_n1_boxes = [
        ("s=1, z=8 (K=10..15)", (8,), (1,), Fraction(2, 3), False),
        ("s=1, z=9", (9,), (1,), Fraction(2, 3), False),
        ("s=1, z=10", (10,), (1,), Fraction(2, 3), False),
        ("s=1, 11<=z<=18", tuple(range(11, 19)), (1,), Fraction(2, 3), False),
        ("s=2, z=7", (7,), (2,), Fraction(1, 3), False),
        ("s=2, z=8", (8,), (2,), Fraction(1, 3), False),
        ("s=2, 9<=z<=17", tuple(range(9, 18)), (2,), Fraction(1, 3), False),
        ("s>=3, z=5", (5,), (3, 4), Fraction(0, 1), False),
        ("s>=3, z=6", (6,), (3, 4, 5), Fraction(0, 1), False),
        ("s>=3, 7<=z<=17 (incl s>=z)", tuple(range(7, 18)), None, Fraction(0, 1), True),
    ]
    for label, zs, ss, lc_frac, incl_sz in hex_n1_boxes:
        z_min = zs[0]
        s_ref = ss[0] if ss is not None else 3
        ub = iv_n1_hex_logc_bound(z_min, s_ref, lc_frac, False)
        if incl_sz:
            ub = max(ub, iv_n1_hex_logc_bound(z_min, z_min, Fraction(0, 1), True))
        c_lim = iv_safe_int_ub(mp.iv.exp(mp.iv.mpf(ub)))
        cnt_b = 0
        for a, b, c in gen_primitive_triples(c_lim):
            cnt_b += 1
            for z in zs:
                cz = c ** z
                for U, V in ((a, b), (b, a)):
                    if ss is not None:
                        s_iter = ss
                    else:
                        s_max = int(z * math.log(c) / math.log(V)) + 1
                        s_iter = range(3, s_max + 1)
                    for s in s_iter:
                        rem = cz - V ** s
                        if rem <= 0:
                            continue
                        UK = U ** (z + 1)
                        while UK < rem:
                            UK *= U
                        assert UK != rem, f"HEX N1 SOL {label}: {(a, b, c, z, s)}"
        print(f"    hex {label:28s}: c<={c_lim:>9,} ({cnt_b:>7,} triples) -> 0 sols", flush=True)
    print(f"  PASSED Suite 2 ({time.time()-t0:.2f}s)")


def suite3_n2_lemmas_and_z_ge_7():
    t0 = time.time()
    print("[Suite 3] n >= 2 Lemma 140.1, Lemma 140.2 & Theorem 140.1 (z >= 7, exact 2^z-cleared):")
    for k in range(3, 50, 2):
        assert iv_rat(25 ** (k - 1), 2 ** k).a > mp.mpf(k)
    for z in range(3, 50):
        assert 3 ** (z - 1) > z and 2 ** (2 * z - 1) > z

    all55 = [(K, z, s) for z in range(2, 7) for s in range(1, z) for K in range(z + 1, 2 * z)]
    gcd_elim, rK_elim, beal_elim = set(), set(), set()
    hex_fib = {(6, 5, 4), (7, 5, 3), (7, 5, 4), (7, 6, 2), (7, 6, 4), (7, 6, 5), (8, 6, 5), (10, 6, 4)}
    runge_11 = {(4, 3, 1), (4, 3, 2), (5, 4, 1), (5, 4, 2), (5, 4, 3), (6, 5, 1), (6, 5, 2),
                (7, 5, 1), (7, 5, 2), (7, 6, 1), (7, 6, 3)}
    for K, z, s in all55:
        d = math.gcd(K, z)
        d0 = math.gcd(s, z - s)
        sp_ = s // d0
        if d >= 2 and s * d <= z * (d - 1):
            gcd_elim.add((K, z, s))
        elif K == 2 * z - 1 or (K, z, s) in {(8, 5, 1), (8, 5, 2), (8, 5, 3)}:
            rK_elim.add((K, z, s))
        elif s >= 3 and z >= 3 and math.gcd(K, (K - z) * sp_) >= 3:
            beal_elim.add((K, z, s))
    assert (len(gcd_elim), len(rK_elim), len(beal_elim), len(hex_fib), len(runge_11)) == (12, 18, 6, 8, 11)
    assert set(all55) == gcd_elim | rK_elim | beal_elim | hex_fib | runge_11

    tot_rK = 0
    for K, z, s in sorted(rK_elim):
        if K == 2 * z - 1:
            if z == 2:
                r_lim = 16
            else:
                brA = ((iv_rat(z) / LOG2_IV) ** iv_rat(2 * z - 1, 4 * z - 4)) * (iv_rat(2) ** iv_rat(-1, 2))
                brB = (iv_rat(2 * z) ** iv_rat(2 * z - 1, 2 * z - 3)) * (iv_rat(2) ** iv_rat(-2 * (z - 1), 2 * z - 3))
                assert brA.b < brB.a
                r_lim = iv_safe_int_ub(brB)
        else:
            r_lim = iv_safe_int_ub(iv_rat(25) / (iv_rat({1: 2, 2: 4, 3: 8}[s]) ** iv_rat(3, 2)))
        for r in range(2, r_lim + 1):
            for s0 in range(1, r):
                if math.gcd(r, s0) != 1:
                    continue
                if ((r - s0) & 1) == 0:
                    c, V, U = (r * r + s0 * s0) // 2, (r * r - s0 * s0) // 2, r * s0
                else:
                    c, V, U = r * r + s0 * s0, r * r - s0 * s0, 2 * r * s0
                tot_rK += 1
                for V1 in get_divs(V):
                    if V1 < 2:
                        continue
                    V2 = V // V1
                    if math.gcd(V1, V2) != 1:
                        continue
                    n = is_exact_int_power(V1 ** s, z - s)
                    if n >= 2:
                        assert (U ** K) * (n ** (K - z)) + (V2 ** s) != c ** z
    print(f"    Lemma 140.1 (12+18+6+8+11=55) & Lemma 140.2 (18 sigs, {tot_rK} pairs): 0 sols")

    for label, zs in [("12<=z<=17", range(12, 18)), ("z=11", (11,)), ("z=10", (10,)), ("z=9", (9,))]:
        lc = max(iv_hex_logc_bound(z, s, list(range(z + 1, 2 * z))) for z in zs for s in range(1, z))
        c_lim = iv_safe_int_ub(mp.iv.exp(mp.iv.mpf(lc)))
        cnt = scan_scaled_box_by_c(c_lim, zs, None)
        print(f"    {label:10s}: iv log c<={float(lc):.4f} (c<={c_lim:,}, {cnt} triples), 0 sols")

    lc_819 = iv_hex_logc_bound(8, 1, [9])
    c_819 = iv_safe_int_ub(mp.iv.exp(mp.iv.mpf(lc_819)))
    chk_819 = scan_by_n_s0_exact(9, 8, 1, 2, floor_kth_root(c_819, 7), c_819)
    print(f"    z=8,s=1,K=9 : iv log c<={float(lc_819):.4f} (c<={c_819:,}, {chk_819} checks), 0 sols")

    lc_81h = iv_hex_logc_bound(8, 1, list(range(10, 16)))
    c_81h = iv_safe_int_ub(mp.iv.exp(mp.iv.mpf(lc_81h)))
    chk_81h = sum(scan_by_n_s0_exact(K, 8, 1, 2, floor_kth_root(c_81h, 7), c_81h) for K in range(10, 16))
    print(f"    z=8,s=1,K>=10: iv log c<={float(lc_81h):.4f} (c<={c_81h:,}, {chk_81h} checks), 0 sols")

    lc_849 = iv_hex_logc_bound(8, 4, [9])
    c_849 = iv_safe_int_ub(mp.iv.exp(mp.iv.mpf(lc_849)))
    chk_849 = scan_floor_exact(9, 8, 4, c_849)
    print(f"    z=8,s=4,K=9 : iv log c<={float(lc_849):.4f} (c<={c_849:,}, {chk_849} checks), 0 sols")

    lc_8r = max(max(iv_hex_logc_bound(8, s, list(range(9, 16))) for s in (2, 3, 5, 6, 7)), iv_hex_logc_bound(8, 4, list(range(10, 16))))
    c_8r = iv_safe_int_ub(mp.iv.exp(mp.iv.mpf(lc_8r)))
    cnt_8r = scan_scaled_box_by_c(c_8r, (8,), (2, 3, 4, 5, 6, 7))
    print(f"    z=8, rest   : iv log c<={float(lc_8r):.4f} (c<={c_8r:,}, {cnt_8r} triples), 0 sols")

    q_opt = iv_rat(34, 10)
    D7 = iv_rat(6, 7)
    j7_c1 = TWO_THIRD_IV * D7
    j7_c2 = (iv_score(q_opt, SIG_S_IV, D7) + iv_score(q_opt, SIG_L_IV, D7)) / iv_rat(2)
    j7_iv = mp.iv.mpf([min(j7_c1.a, j7_c2.a), min(j7_c1.b, j7_c2.b)])
    exp6_iv = LOG3_IV / iv_rat(2) + iv_max0(mp.iv.log(iv_rat(6)) + iv_budget(q_opt)) + LOG3_IV / iv_rat(2) + LOG2_IV
    eps6_iv = mp.iv.log(iv_rat(1) + iv_rat(5) ** iv_rat(-2))
    c_coeff_iv = iv_rat(7) * j7_iv - iv_rat(7, 3) - iv_rat(5, 6)
    logn_iv = (exp6_iv + eps6_iv - c_coeff_iv * mp.iv.log(iv_rat(65))) / iv_rat(25, 6)
    assert mp.iv.exp(logn_iv).b < mp.mpf(2)
    print(f"    z=7,s=1 [Fiber.six q=3.4]: n < {float(mp.iv.exp(logn_iv).b):.4f} < 2 (IMPOSSIBLE!)")

    q_l = iv_rat(31, 8)
    j7l_c2 = (iv_score(q_l, SIG_S_IV, D7) + iv_score(q_l, SIG_L_IV, D7)) / iv_rat(2)
    j7l_iv = mp.iv.mpf([min(j7_c1.a, j7l_c2.a), min(j7_c1.b, j7l_c2.b)])
    exp6l_iv = LOG3_IV / iv_rat(2) + iv_max0(mp.iv.log(iv_rat(6)) + iv_budget(q_l)) + LOG3_IV / iv_rat(2) + LOG2_IV
    c_coeff_l = iv_rat(7) * j7l_iv - iv_rat(7, 3) - iv_rat(5, 6)
    logn_l = (exp6l_iv + eps6_iv - c_coeff_l * mp.iv.log(iv_rat(65))) / iv_rat(25, 6)
    c_71l = iv_safe_int_ub(mp.iv.exp((exp6l_iv + eps6_iv - iv_rat(25, 6) * LOG2_IV) / c_coeff_l))
    chk_71l = sum(scan_by_n_s0_exact(K, 7, 1, 2, 2, c_71l) for K in range(8, 14))
    print(f"    z=7,s=1 [Lean q=31/8]    : n < {float(mp.iv.exp(logn_l).b):.4f} (n=2, c<={c_71l:,}, {chk_71l} checks), 0 sols")

    lc_72 = iv_hex_logc_bound(7, 2, list(range(8, 14)))
    c_72 = iv_safe_int_ub(mp.iv.exp(mp.iv.mpf(lc_72)))
    cnt_72 = scan_scaled_box_by_c(c_72, (7,), (2,))
    lc_7r = max(iv_hex_logc_bound(7, s, list(range(8, 14))) for s in (3, 4, 5, 6))
    c_7r = iv_safe_int_ub(mp.iv.exp(mp.iv.mpf(lc_7r)))
    cnt_7r = scan_scaled_box_by_c(c_7r, (7,), (3, 4, 5, 6))
    print(f"    z=7, s=2    : iv log c<={float(lc_72):.4f} (c<={c_72:,}, {cnt_72} triples), 0 sols")
    print(f"    z=7, s=3..6 : iv log c<={float(lc_7r):.4f} (c<={c_7r:,}, {cnt_7r} triples), 0 sols")
    print(f"  PASSED Suite 3 ({time.time()-t0:.2f}s)")


def suite4_n2_z_2_to_6_and_export():
    t0 = time.time()
    print("[Suite 4] Theorem 140.2 (ALL 55/55 sigs + export runge_certificates.json):")
    # 6 Beal signatures
    beal6 = [(6, 4, 3), (6, 5, 3), (8, 5, 4), (8, 6, 4), (9, 6, 5), (10, 6, 5)]
    for K, z, s in beal6:
        g = math.gcd(K, (K - z) * s // math.gcd(z, s))
        assert s >= 3 and z >= 3 and g >= 3

    # 8 Hex/Fiber boxes
    lc_654 = iv_fiber_logc_bound("four", 5, 4, 6, Fraction(25, 10))
    c_654 = iv_safe_int_ub(mp.iv.exp(mp.iv.mpf(lc_654)))
    cnt = scan_scaled_box_by_c(c_654, (5,), (4,), [6])
    print(f"    Hex/Fib ( 6,5,4) [Fiber.four q=2.5, M=5>=4]: c<={c_654:,} ({cnt} triples), 0 sols")

    for K, z, s in [(7, 5, 3), (7, 5, 4), (7, 6, 5), (8, 6, 5), (10, 6, 4)]:
        lc = iv_hex_logc_bound(z, s, [K])
        c_lim = iv_safe_int_ub(mp.iv.exp(mp.iv.mpf(lc)))
        cnt = scan_scaled_box_by_c(c_lim, (z,), (s,), [K])
        print(f"    Hex/Fib ({K:2d},{z},{s}) [Global.hex]             : c<={c_lim:,} ({cnt} triples), 0 sols")

    lc_764 = iv_hex_logc_bound(6, 4, [7])
    c_764 = iv_safe_int_ub(mp.iv.exp(mp.iv.mpf(lc_764)))
    chk_764 = scan_floor_exact(7, 6, 4, c_764)
    print(f"    Hex/Fib ( 7,6,4) [Global.hex, floor]      : c<={c_764:,} ({chk_764} checks), 0 sols")

    max_lc_762 = mp.mpf(0)
    max_n_762 = 2
    for li in range(100):
        l_range = (Fraction(li, 100), Fraction(li + 1, 100))
        lc_h = iv_hex_logc_bound(6, 2, [7], l_range)
        lc_f = None
        for qi in range(15, 80, 2):
            val = iv_fiber_logc_bound("six", 6, 2, 7, Fraction(qi, 10), l_range)
            if val is not None and (lc_f is None or val < lc_f):
                lc_f = val
        lc_sub = lc_h if lc_f is None else min(lc_h, lc_f)
        if lc_sub > max_lc_762:
            max_lc_762 = lc_sub
        # Safe upper endpoint!
        n_sub = iv_safe_int_ub(mp.iv.exp(iv_rat(1, 2) * iv_from_frac(l_range[1]) * mp.iv.mpf(lc_sub)))
        if n_sub > max_n_762:
            max_n_762 = n_sub
    c_762 = iv_safe_int_ub(mp.iv.exp(mp.iv.mpf(max_lc_762)))
    chk_762 = scan_by_n_s0_exact(7, 6, 2, 2, max_n_762, c_762)
    print(f"    Hex/Fib ( 7,6,2) [Hex+Fib6 100-iv]        : log c<={float(max_lc_762):.4f}, n<={max_n_762} ({chk_762:,} checks), 0 sols", flush=True)

    # 11 Rouché–Cauchy 2-poly Runge certificates + JSON export
    runge_cfgs = [
        (4, 3, 1, 4, 3, 64), (4, 3, 2, 4, 3, 64),
        (5, 4, 1, 4, 4, 48), (5, 4, 2, 4, 4, 48), (5, 4, 3, 4, 4, 48),
        (6, 5, 1, 4, 4, 64), (6, 5, 2, 4, 4, 64),
        (7, 5, 1, 4, 4, 48), (7, 5, 2, 4, 4, 48),
        (7, 6, 1, 8, 12, 48), (7, 6, 3, 8, 12, 48),
    ]
    exported = []
    for K, z, s, We, lXt, R in runge_cfgs:
        cert = certify_runge_pair_iv(K, z, s, We, lXt, R)
        if (K, z, s) == (7, 6, 1):
            D6 = iv_rat(5, 6)
            eps6 = mp.iv.log(iv_rat(1) + iv_rat(5) ** iv_rat(-5, 3))
            log_c_cap = iv_rat(7, 6) * mp.iv.mpf(cert["logX0"]) + iv_rat(1, 6) * LOG54_IV
            best_logn, best_q = None, None
            for qi in range(25, 46):
                q_iv = iv_rat(qi, 10)
                j6_c1 = TWO_THIRD_IV * D6
                j6_c2 = (iv_score(q_iv, SIG_S_IV, D6) + iv_score(q_iv, SIG_L_IV, D6)) / iv_rat(2)
                j6_iv = mp.iv.mpf([min(j6_c1.a, j6_c2.a), min(j6_c1.b, j6_c2.b)])
                exp6 = LOG3_IV / iv_rat(2) + iv_max0(mp.iv.log(iv_rat(6)) + iv_budget(q_iv)) + LOG3_IV / iv_rat(2) + LOG2_IV
                c_part = iv_rat(5, 6) - (iv_rat(6) * j6_iv - iv_rat(2))
                if c_part.a <= 0:
                    continue
                ln_iv = (exp6 + eps6 + c_part * log_c_cap) / (iv_rat(10, 3) + c_part)
                if best_logn is None or ln_iv.b < best_logn:
                    best_logn, best_q = ln_iv.b, qi / 10.0
            n_max = max(2, iv_safe_int_ub(mp.iv.exp(mp.iv.mpf(best_logn))))
            c_max = iv_safe_int_ub(mp.iv.exp(log_c_cap - LOG2_IV))
            chk = scan_by_n_s0_exact(7, 6, 1, 2, n_max, c_max)
            extra = f"Fiber6(10/3,q={best_q:.1f}) n<={n_max}, logc<={float(log_c_cap.b):.2f}, {chk:,} checks"
        elif (K, z, s) == (7, 6, 3):
            lc_lo = iv_hex_logc_bound(6, 3, [7], (Fraction(0), Fraction(1, 2)))
            c_lo = iv_safe_int_ub(mp.iv.exp(mp.iv.mpf(lc_lo)))
            n_lo_max = iv_safe_int_ub(mp.iv.exp(iv_rat(1, 2) * mp.iv.mpf(lc_lo)))
            chk_lo = scan_by_n_s0_exact(7, 6, 3, 2, n_lo_max, c_lo)
            log_c_hi = (iv_rat(7, 9) * (mp.iv.mpf(cert["logX0"]) + iv_rat(1, 7) * LOG54_IV)).b
            c_hi = iv_safe_int_ub(mp.iv.exp(mp.iv.mpf(log_c_hi)))
            chk_hi = scan_763_high_lam(c_hi)
            extra = f"lam<=.5: logc<={float(lc_lo):.2f} ({chk_lo:,}); lam>=.5: logc<={float(log_c_hi):.2f} ({chk_hi:,})"
        else:
            X_lim = cert["X0_ceil"]
            chk = scan_X_range(K, z, s, X_lim)
            extra = f"X<={X_lim:,} ({chk:,} checks)"
        print(
            f"    Runge ({K:2d},{z},{s}) W={cert['W']:2d} rho={cert['rho_num']}/{cert['rho_den']} "
            f"logX0={float(cert['logX0']):5.2f} tails=({cert['tails'][0]:.1e},{cert['tails'][1]:.1e}) "
            f"iv={cert['n_iv']} | {extra} -> 0 sols ({cert['dt']:.1f}s)",
            flush=True,
        )
        exported.append({k: v for k, v in cert.items() if k not in ("logX0", "dt")})

    cert_path = OUT_DIR / "runge_certificates.json"
    with open(cert_path, "w", encoding="utf-8") as f:
        json.dump({"format": "jesmanowicz-runge-cert-v1", "dps": 50, "certificates": exported}, f, indent=2)
    print(f"  Exported {len(exported)} certificates -> {cert_path.name}")
    print(f"  PASSED Suite 4 ({time.time()-t0:.2f}s)")


if __name__ == "__main__":
    t_start = time.time()
    suite1_constants_and_asymptotics()
    suite2_n1_complete()
    suite3_n2_lemmas_and_z_ge_7()
    suite4_n2_z_2_to_6_and_export()
    print(f"ALL STANDALONE VERIFICATION SUITES PASSED ({time.time()-t_start:.1f}s).")
