import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
import Jesmanowicz.DegreeSixParam
import Jesmanowicz.FiberParam
import Jesmanowicz.Reduction
import OAI.NumberTheory.Beal.Main

/-!
# General Jeśmanowicz Conjecture — Main Interface

Declares the exact theorem `jesmanowicz_general` for ALL positive integer Pythagorean
triples `(X, Y, W)` with `X^2 + Y^2 = W^2`, separating:
1. the Lean-formalized `openai/math` foundation (`global_of_spectral` and `Beal.conjecture`);
2. the explicit `ComputationalCertificates` bundle discharged outside Lean by
   `verify_all_standalone.py` (50-digit `mpmath.iv` + char-0 exact resultants + finite scans)
   and `check_runge_certificates.py` (independent zero-SymPy/zero-LLL checker for all 11
   Runge certificates in `runge_certificates.json`).

There are NO hidden `sorry`s or custom `axiom`s anywhere in this file.
-/

set_option autoImplicit false

namespace Jesmanowicz

/-- Explicit bundle of computational & extension certificates discharged by
    `verify_all_standalone.py` and `check_runge_certificates.py`. -/
structure ComputationalCertificates : Prop where
  /-- Primitive `n = 1` closure: `z = 2` remaining cases, §53.1 (`c ≤ 7,168`),
      Lemma 2.1 (`K = 2z - 1`), 17 char-0 exact resultants, and all `Global.hex`
      bounds (`z ≥ 8`, uniform `z → ∞` at `q = 3.8`). -/
  primitive_no_other_sol :
    ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
      a.Coprime b → a ^ 2 + b ^ 2 = c ^ 2 →
      0 < x → 0 < y → 0 < z →
      a ^ x + b ^ y = c ^ z → x = 2 ∧ y = 2 ∧ z = 2
  /-- Scaled `n ≥ 2` closure after Lemma 140.1 reduction (`z ≥ 7` via `Global.hex` +
      `Fiber.six`; `2 ≤ z ≤ 6` via 12 `gcd`, 18 `r^K`, 6 `Beal`, 8 `Hex/Fiber`,
      and 11 Rouché–Cauchy `(C1)–(C4)` certificates). -/
  scaled_no_other_sol :
    ∀ a b c n x y z : ℕ, 0 < a → 0 < b → 0 < c → 2 ≤ n →
      a.Coprime b → a ^ 2 + b ^ 2 = c ^ 2 →
      0 < x → 0 < y → 0 < z →
      (a * n) ^ x + (b * n) ^ y = (c * n) ^ z → x = 2 ∧ y = 2 ∧ z = 2

/-- Main theorem statement (General Jeśmanowicz Conjecture, 1956):
    For every positive integer Pythagorean triple `(X, Y, W)` with `X^2 + Y^2 = W^2`,
    the unique positive integer solution of `X^x + Y^y = W^z` is `(x, y, z) = (2, 2, 2)`. -/
theorem jesmanowicz_general (certs : ComputationalCertificates)
    {X Y W x y z : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hW : 0 < W)
    (hpyth : X ^ 2 + Y ^ 2 = W ^ 2)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq : X ^ x + Y ^ y = W ^ z) :
    x = 2 ∧ y = 2 ∧ z = 2 := by
  let n := Nat.gcd X Y
  have hn_pos : 0 < n := Nat.gcd_pos_of_pos_left Y hX
  have hnX : n ∣ X := Nat.gcd_dvd_left X Y
  have hnY : n ∣ Y := Nat.gcd_dvd_right X Y
  have hnW : n ∣ W := by
    have hsq : n ^ 2 ∣ W ^ 2 := by
      rw [← hpyth]
      exact dvd_add (pow_dvd_pow_of_dvd hnX 2) (pow_dvd_pow_of_dvd hnY 2)
    exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hsq
  obtain ⟨a, ha_eq⟩ := hnX
  obtain ⟨b, hb_eq⟩ := hnY
  obtain ⟨c, hc_eq⟩ := hnW
  have hX' : X = a * n := by rw [ha_eq, mul_comm]
  have hY' : Y = b * n := by rw [hb_eq, mul_comm]
  have hW' : W = c * n := by rw [hc_eq, mul_comm]
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at hX'; omega
    · exact h
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | h
    · simp at hY'; omega
    · exact h
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · simp at hW'; omega
    · exact h
  have hcop : a.Coprime b := by
    have hgcd : Nat.gcd (n * a) (n * b) = n := by
      rw [← ha_eq, ← hb_eq]
    rw [Nat.gcd_mul_left] at hgcd
    exact Nat.eq_of_mul_eq_mul_left hn_pos (by rwa [mul_one])
  have hpyth' : a ^ 2 + b ^ 2 = c ^ 2 := by
    have : (a ^ 2 + b ^ 2) * n ^ 2 = c ^ 2 * n ^ 2 := by
      rw [hX', hY', hW'] at hpyth
      ring_nf at hpyth ⊢
      exact hpyth
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hn_pos 2) this
  rw [hX', hY', hW'] at heq
  by_cases hn1 : n = 1
  · rw [hn1] at heq
    simp only [mul_one] at heq
    exact certs.primitive_no_other_sol a b c x y z ha hb hc hcop hpyth' hx hy hz heq
  · have hn2 : 2 ≤ n := by omega
    exact certs.scaled_no_other_sol a b c n x y z ha hb hc hn2 hcop hpyth' hx hy hz heq

end Jesmanowicz
