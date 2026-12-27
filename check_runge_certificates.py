#!/usr/bin/env python3
"""
check_runge_certificates.py — Independent zero-SymPy, zero-LLL checker for all
11 Rouché–Cauchy 2-polynomial Runge certificates exported to runge_certificates.json.

Dependencies: Python 3.10+ stdlib + mpmath ONLY.
Re-verifies independently from raw integer polynomial coefficients:
  (0) Exact Laurent vanishing at ALL t^(-m) for m = W..0 (exact Fraction arithmetic);
  (1) (C1) Real-branch bracket G([0, t0], 3/4) > 0 > G([0, t0], 5/4) in 50-digit mpmath.iv;
  (2) (C2) 256-segment circle covering Rouché disk eps1(rho) + eps2(rho) < m0_lo;
  (3) (C3) Cauchy bound M_P(rho) and sum_{r=1}^R |c_r| t0^r + tail < 1 for both P1, P2;
  (4) (C4) Leading-term dominance on (0, t1] and mpmath.iv bisection zero-free proof on [t1, t0].
"""

from fractions import Fraction
import json
from pathlib import Path
import time

import mpmath as mp

assert __debug__, "Assertions must be enabled (do not run with python -O)."

mp.iv.dps = 50
mp.mp.dps = 60


def iv_rat(p: int, q: int = 1):
    return mp.iv.mpf(p) / mp.iv.mpf(q)


def iv_from_frac(f: Fraction):
    return mp.iv.mpf(f.numerator) / mp.iv.mpf(f.denominator)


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


def verify_one(cert: dict):
    t0_wall = time.time()
    K, z, s, W, R = cert["K"], cert["z"], cert["s"], cert["W"], cert["R"]
    rho_iv = iv_rat(cert["rho_num"], cert["rho_den"])
    t0_iv = mp.iv.mpf(cert["t0_str"])
    t1_mpf = mp.mpf(cert["t1_str"])
    mons = [tuple(m) for m in cert["mons"]]
    p1 = [int(x) for x in cert["P1_coeffs"]]
    p2 = [int(x) for x in cert["P2_coeffs"]]
    assert any(p1) and any(p2) and len(p1) == len(mons) and len(p2) == len(mons)
    step_d = 2 * z - K
    L = W + R + 2

    # (0) Recompute exact Fraction series and verify Laurent vanishing at ALL m = W..0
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

    for vec in (p1, p2):
        for m in range(W, -1, -1):
            val = Fraction(0)
            for coef, (a, b, c) in zip(vec, mons):
                if coef:
                    idx = K * a + z * b + step_d * c - m
                    if 0 <= idx < L:
                        val += coef * (wpows[a] if a > 0 else dpows[c])[idx]
            assert val == 0, f"Non-zero principal part at m={m} for {(K, z, s)}"

    # (1) C1: Real-branch bracket on [0, t0]
    t_range = mp.iv.mpf([mp.mpf(0), t0_iv.b])
    t2 = t_range ** (2 * (K - z))
    tb = t_range ** (K * (z - s))
    for v_frac, expect_pos in ((Fraction(3, 4), True), (Fraction(5, 4), False)):
        vv = iv_from_frac(v_frac)
        tv2 = iv_rat(1, 4) * t2 * (vv ** 2)
        gv = ((iv_rat(1) + tv2) ** z) - (vv ** z) - tb * (vv ** (z - s)) * ((iv_rat(1) - tv2) ** s)
        assert (gv.a > 0) if expect_pos else (gv.b < 0), f"(C1) failed for {(K, z, s)}"

    # (2) C2: 256-segment Rouché disk covering
    dv_iv = iv_rat(1, 4)
    two_pi_iv = iv_rat(2) * mp.iv.pi
    m0_lo = None
    for k in range(256):
        th_iv = mp.iv.mpf([iv_rat(k, 256).a, iv_rat(k + 1, 256).b]) * two_pi_iv
        vv = mp.iv.mpc(iv_rat(1) + dv_iv * mp.iv.cos(th_iv), dv_iv * mp.iv.sin(th_iv))
        diff = iv_rat(1) - iv_mpc_pow_nat(vv, z)
        norm_lo = mp.iv.sqrt(diff.real ** 2 + diff.imag ** 2).a
        if m0_lo is None or norm_lo < m0_lo:
            m0_lo = norm_lo
    op_dv = iv_rat(1) + dv_iv
    q_iv = iv_rat(1, 4) * (rho_iv ** (2 * (K - z))) * (op_dv ** 2)
    eps1 = ((iv_rat(1) + q_iv) ** z) - iv_rat(1)
    eps2 = (rho_iv ** (K * (z - s))) * (op_dv ** (z - s)) * ((iv_rat(1) + q_iv) ** s)
    assert (eps1 + eps2).b < m0_lo, f"(C2) failed for {(K, z, s)}"

    # (3) C3: M_P(rho) and |P_i(t)| < 1 on [0, t0]
    d_bd_iv = (iv_rat(1) + dv_iv) / iv_rat(2)
    w_bd_iv = (iv_rat(1) + q_iv) / (iv_rat(1) - dv_iv)
    assert t0_iv.b < rho_iv.a
    ratio = t0_iv / rho_iv
    c_lists, M_list = [], []
    for vec in (p1, p2):
        cf = []
        for r in range(1, R + 1):
            val = Fraction(0)
            for coef, (a, b, c) in zip(vec, mons):
                if coef:
                    idx = K * a + z * b + step_d * c + r
                    if 0 <= idx < L:
                        val += coef * (wpows[a] if a > 0 else dpows[c])[idx]
            cf.append(val)
        M_iv = mp.iv.mpf(0)
        for coef, (a, b, c) in zip(vec, mons):
            if coef:
                M_iv += mp.iv.mpf(abs(coef)) * (rho_iv ** (-(K * a + z * b + step_d * c))) * (w_bd_iv ** a) * (d_bd_iv ** c)
        sum_iv, tp = mp.iv.mpf(0), t0_iv
        for x in cf:
            sum_iv += abs(iv_from_frac(x)) * tp
            tp *= t0_iv
        tail_iv = M_iv * (ratio ** (R + 1)) / (iv_rat(1) - ratio)
        assert (sum_iv + tail_iv).b < mp.mpf(1), f"(C3) failed for {(K, z, s)}"
        c_lists.append([iv_from_frac(x) for x in cf])
        M_list.append(M_iv)

    # (4) C4: Leading-term dominance on (0, t1] + bisection on [t1, t0]
    r1 = next(i + 1 for i, ivc in enumerate(c_lists[0]) if not (ivc.a <= 0 <= ivc.b))
    c1_lead_iv = abs(c_lists[0][r1 - 1])
    t_pos = mp.iv.mpf([mp.mpf(0), t1_mpf])
    rest_acc, tp = mp.iv.mpf(0), t_pos
    for ca in c_lists[0][r1:]:
        rest_acc += abs(ca) * tp
        tp *= t_pos
    rt = t_pos / rho_iv
    tail_div = M_list[0] * (rt ** (R + 1 - r1)) / ((rho_iv ** r1) * (iv_rat(1) - rt))
    assert (rest_acc + tail_div).b < c1_lead_iv.a, f"(C4a) dominance failed for {(K, z, s)}"

    def eval_iv(c_iv, M_iv, t_iv):
        th = mp.iv.mpf(t_iv.b)
        r_ = th / rho_iv
        tb = (M_iv * (r_ ** (R + 1)) / (iv_rat(1) - r_)).b
        acc, tp = mp.iv.mpf(0), t_iv
        for coef in c_iv:
            acc += coef * tp
            tp *= t_iv
        return acc + mp.iv.mpf([-tb, tb])

    n_iv = 0
    if t1_mpf < t0_iv.b:
        stack = [(t1_mpf, mp.mpf(t0_iv.b))]
        while stack:
            a, b = stack.pop()
            t_iv = mp.iv.mpf([a, b])
            if mp.mpf(0) not in eval_iv(c_lists[0], M_list[0], t_iv):
                n_iv += 1
                continue
            if mp.mpf(0) not in eval_iv(c_lists[1], M_list[1], t_iv):
                n_iv += 1
                continue
            assert b - a > mp.mpf("1e-18") and n_iv < 50000, f"(C4b) failed for {(K, z, s)}"
            mid = (a + b) / mp.mpf(2)
            stack.append((a, mid))
            stack.append((mid, b))
    print(f"  OK ({K:2d},{z},{s}): W={W:2d}, rho={cert['rho_num']}/{cert['rho_den']}, C0-C4 verified, iv={n_iv} ({time.time()-t0_wall:.2f}s)")


def main():
    p = Path(__file__).resolve().parent / "runge_certificates.json"
    with open(p, encoding="utf-8") as f:
        data = json.load(f)
    certs = data["certificates"]
    print(f"Independently checking {len(certs)} Runge certificates from {p.name} (zero SymPy/LLL):")
    t0 = time.time()
    for c in certs:
        verify_one(c)
    print(f"ALL {len(certs)}/{len(certs)} RUNGE CERTIFICATES INDEPENDENTLY VERIFIED ({time.time()-t0:.2f}s).")


if __name__ == "__main__":
    main()
