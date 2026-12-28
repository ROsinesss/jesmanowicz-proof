import Mathlib.Tactic
import Jesmanowicz.Reduction
import Jesmanowicz.Elementary
import Jesmanowicz.PrimitiveElementary

/-!
# Scaled Elementary Eliminations (`gcd12` and Lemma 140.2 / `rK18`)

Proves (100% unconditionally, ONLY standard Lean axioms `[propext, Classical.choice, Quot.sound]`):
1. `scaled_gcd12_elim`: eliminates all 12 signatures in `Reduction.gcd12` directly from
   `ScaledReduced.hgcd_cond`;
2. **Lemma 140.2 (`scaled_rK18_elim`)**: eliminates all 18 signatures in `Reduction.rK18`
   (including ALL `z = 2` signatures for `n ≥ 2`!) via generalized `r^K` congruence
   (`r ≤ 6` for `z = 2`, `r ≤ 9` for `3 ≤ z ≤ 6` and `(8, 5, s)`) and pure kernel `decide`.

There are NO `sorry`s, NO `admit`s, NO custom `axiom`s, and NO `native_decide` anywhere in this file.
-/

set_option autoImplicit false

namespace Jesmanowicz.ScaledElementary

open Jesmanowicz.Elementary Jesmanowicz.PrimitiveElementary

/-! ## 1. Elimination of all 12 `gcd(K, z)` signatures -/

/-- All 12 signatures in `Reduction.gcd12` are eliminated unconditionally by `hgcd_cond`. -/
theorem scaled_gcd12_elim {a b c n K z s U V1 V2 : ℕ}
    (hr : ScaledReduced a b c n K z s U V1 V2)
    (hmem : (K, z, s) ∈ Reduction.gcd12) : False := by
  unfold Reduction.gcd12 at hmem
  rw [List.mem_filter] at hmem
  have hd_prop : 2 ≤ Nat.gcd K z ∧ s * Nat.gcd K z ≤ z * (Nat.gcd K z - 1) :=
    of_decide_eq_true (by simpa using hmem.2)
  have hlt := hr.hgcd_cond (Nat.gcd K z) rfl hd_prop.1
  omega

/-! ## 2. Helper extracting `PythPrim U V c` from `ScaledReduced` -/

private lemma scaled_pyth_param {a b c n K z s U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hr : ScaledReduced a b c n K z s U V1 V2) :
    ∃ g r s0 : ℕ,
      (g = 1 ∨ g = 2) ∧ 1 ≤ s0 ∧ s0 < r ∧ r.Coprime s0 ∧
      c + V1 * V2 = g * r ^ 2 ∧ c - V1 * V2 = g * s0 ^ 2 ∧ U = g * r * s0 ∧
      PythPrim U (V1 * V2) c := by
  have hprimUV : PythPrim U (V1 * V2) c := by
    rcases hr.uv_perm with ⟨rfl, hmul⟩ | ⟨rfl, hmul⟩
    · rw [hmul]; exact hp
    · rw [hmul]; exact ⟨hp.2.1, hp.1, hp.2.2.1, hp.2.2.2.1.symm, by linarith [hp.2.2.2.2]⟩
  obtain ⟨g, r, s0, hg, hs01, hs0r, hcop_rs, hadd, hsub, hU⟩ := pyth_param hprimUV
  exact ⟨g, r, s0, hg, hs01, hs0r, hcop_rs, hadd, hsub, hU, hprimUV⟩

/-! ## 3. Lemma 140.2 `r` upper bounds -/

private lemma scaled_2z_sub_1_r_le {a b c n z s U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n)
    (hz2 : 2 ≤ z) (hz6 : z ≤ 6)
    (hr : ScaledReduced a b c n (2 * z - 1) z s U V1 V2) :
    ∃ g r s0 : ℕ,
      (g = 1 ∨ g = 2) ∧ 1 ≤ s0 ∧ s0 < r ∧ r ≤ 9 ∧ r.Coprime s0 ∧
      c + V1 * V2 = g * r ^ 2 ∧ c - V1 * V2 = g * s0 ^ 2 ∧ U = g * r * s0 := by
  obtain ⟨g, r, s0, hg, hs01, hs0r, hcop_rs, hadd, hsub, hU, hprimUV⟩ := scaled_pyth_param hp hr
  refine ⟨g, r, s0, hg, hs01, hs0r, ?_, hcop_rs, hadd, hsub, hU⟩
  set V := V1 * V2
  set A := r ^ 2
  set B := s0 ^ 2
  set mg := 2 / g
  have hV_lt_c : V < c := (Elementary.pyth_bounds hprimUV).2.2.2.2.2
  have hB1 : 1 ≤ B := by dsimp [B]; nlinarith only [hs01]
  have hB_pos : 0 < B := by omega
  have hn_pos : 0 < n := by omega
  have hz_pos : 0 < z := by omega
  have h2c : A + B = mg * c := by rcases hg with rfl | rfl <;> (dsimp [A, B, mg]; omega)
  have h2V : A - B = mg * V := by rcases hg with rfl | rfl <;> (dsimp [A, B, mg]; omega)
  have hBA : B < A := Nat.pow_lt_pow_left hs0r (by norm_num)
  have hA_ge4 : 4 ≤ A := by
    have : 2 ≤ r := by omega
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ r ^ 2 := Nat.pow_le_pow_left this 2
  have hA_pos : 0 < A := by omega
  have hmg_le2 : mg ≤ 2 := by rcases hg with rfl | rfl <;> decide
  have hmg_pos : 0 < mg := by rcases hg with rfl | rfl <;> decide
  have hKz : 2 * z - 1 - z = z - 1 := by omega
  have hmain : U ^ (2 * z - 1) * n ^ (z - 1) + V2 ^ s = c ^ z := by
    simpa [hKz] using hr.heq
  have hB_pow : B ^ (2 * z - 1) * n ^ (2 * (z - 1)) < A := by
    have h1 : U ^ (2 * z - 1) * n ^ (z - 1) < c ^ z := by
      have : 0 < V2 ^ s := pow_pos hr.hV2_pos s; omega
    have hc_le : c < g * A := by rcases hg with rfl | rfl <;> omega
    have h2 : (g * r * s0) ^ (2 * z - 1) * n ^ (z - 1) < (g * A) ^ z :=
      lt_of_lt_of_le (hU ▸ h1) (Nat.pow_le_pow_left hc_le.le z)
    rw [mul_pow, mul_pow, mul_pow] at h2
    have hAz : A ^ z = r ^ (2 * z) := by rw [← pow_mul]
    rw [hAz, show r ^ (2 * z) = r ^ (2 * z - 1) * r by rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at h2
    have hgz : g ^ z ≤ g ^ (2 * z - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : g ^ z * (s0 ^ (2 * z - 1) * n ^ (z - 1)) * r ^ (2 * z - 1) <
        g ^ z * r * r ^ (2 * z - 1) := by
      calc g ^ z * (s0 ^ (2 * z - 1) * n ^ (z - 1)) * r ^ (2 * z - 1)
          ≤ g ^ (2 * z - 1) * (s0 ^ (2 * z - 1) * n ^ (z - 1)) * r ^ (2 * z - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hgz)
        _ = g ^ (2 * z - 1) * r ^ (2 * z - 1) * s0 ^ (2 * z - 1) * n ^ (z - 1) := by ring
        _ < g ^ z * (r ^ (2 * z - 1) * r) := h2
        _ = g ^ z * r * r ^ (2 * z - 1) := by ring
    have hsr : s0 ^ (2 * z - 1) * n ^ (z - 1) < r :=
      lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_right h3 (Nat.zero_le _)) (Nat.zero_le _)
    have hsq := Nat.pow_lt_pow_left hsr (by norm_num : 2 ≠ 0)
    have h1' : (s0 ^ (2 * z - 1) * n ^ (z - 1)) ^ 2 = B ^ (2 * z - 1) * n ^ (2 * (z - 1)) := by
      dsimp [B]
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (2 * z - 1) 2, mul_comm (z - 1) 2]
    rwa [h1'] at hsq
  have hmgV2_lt : 2 * mg * V2 < A := by
    have hV2_le : 2 * V2 ≤ V := by
      have h1 : V1 * V2 = V := rfl
      calc 2 * V2 ≤ V1 * V2 := Nat.mul_le_mul_right V2 hr.hV1_gt
        _ = V := h1
    have : 2 * mg * V2 ≤ mg * V := by
      calc 2 * mg * V2 = mg * (2 * V2) := by ring
        _ ≤ mg * V := Nat.mul_le_mul_left mg hV2_le
    omega
  have hV2_term_lt : 2 ^ s * (mg ^ z * V2 ^ s) < 2 ^ (z - s) * A ^ s := by
    have h1 : (2 * mg * V2) ^ s < A ^ s := Nat.pow_lt_pow_left hmgV2_lt (by have := hr.hs_pos; omega)
    have hsplit : mg ^ z = mg ^ (z - s) * mg ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hr.hs_lt_z.le]
    calc 2 ^ s * (mg ^ z * V2 ^ s)
        = mg ^ (z - s) * (2 * mg * V2) ^ s := by rw [hsplit, mul_pow, mul_pow]; ring
      _ < mg ^ (z - s) * A ^ s := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
      _ ≤ 2 ^ (z - s) * A ^ s := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmg_le2 _)
  have hmgV2_pos : 0 < mg ^ z * V2 ^ s := mul_pos (pow_pos hmg_pos z) (pow_pos hr.hV2_pos s)
  have hmg_term_le : mg ^ z * V2 ^ s < z * A ^ (z - 1) := by
    have h1 : 2 ^ (z - s) * A ^ s ≤ 2 ^ s * (z * A ^ (z - 1)) := by
      have hsz : s < z := hr.hs_lt_z
      by_cases ht1 : z - s = 1
      · rw [ht1, pow_one, show s = z - 1 by omega]
        have h2le : 2 ≤ 2 ^ (z - 1) * z := by
          have hz1 : 1 ≤ z - 1 := by omega
          have h2pow : 2 ≤ 2 ^ (z - 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (z - 1) := Nat.pow_le_pow_right (by norm_num) hz1
          calc 2 ≤ 2 * z := by omega
            _ ≤ 2 ^ (z - 1) * z := Nat.mul_le_mul_right z h2pow
        simpa only [mul_assoc] using Nat.mul_le_mul_right (A ^ (z - 1)) h2le
      · set t := z - s
        have ht2 : 2 ≤ t := by omega
        have hpow_le : ∀ k : ℕ, 2 ≤ k → 2 ^ k ≤ 4 ^ (k - 1) := by
          intro k
          induction k with
          | zero => intro hk; omega
          | succ m ih =>
            intro hk
            by_cases hm2 : m < 2
            · have hm1 : m = 1 := by omega
              subst hm1; norm_num
            · calc 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
                _ ≤ 2 * 4 ^ (m - 1) := Nat.mul_le_mul_left 2 (ih (by omega))
                _ ≤ 4 * 4 ^ (m - 1) := Nat.mul_le_mul_right _ (by norm_num)
                _ = 4 ^ m := by rw [← pow_succ', show m - 1 + 1 = m by omega]
        have h4A : 4 ^ (t - 1) ≤ A ^ (t - 1) := Nat.pow_le_pow_left hA_ge4 _
        have hA_split : A ^ (z - 1) = A ^ (t - 1) * A ^ s := by
          rw [← pow_add]; congr 1; omega
        rw [hA_split]
        calc 2 ^ t * A ^ s ≤ A ^ (t - 1) * A ^ s := Nat.mul_le_mul_right _ ((hpow_le t ht2).trans h4A)
          _ ≤ (2 ^ s * z) * (A ^ (t - 1) * A ^ s) :=
            Nat.le_mul_of_pos_left _ (mul_pos (pow_pos (by norm_num) s) (by omega))
          _ = 2 ^ s * (z * (A ^ (t - 1) * A ^ s)) := by ring
    have hlt : 2 ^ s * (mg ^ z * V2 ^ s) < 2 ^ s * (z * A ^ (z - 1)) :=
      lt_of_lt_of_le hV2_term_lt h1
    exact lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
  have hadd_ge : A ^ z + z * A ^ (z - 1) * B ≤ (A + B) ^ z := by
    rw [add_comm A B, add_pow]
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (z + 1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]; rcases hx with rfl | rfl <;> omega
    have hle := Finset.sum_le_sum_of_subset
      (f := fun m => B ^ m * A ^ (z - m) * Nat.choose z m) hsub
    rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)] at hle
    simpa [Nat.choose_one_right, mul_comm, mul_left_comm, mul_assoc] using hle
  set N0 := (A + B) ^ z - A ^ z - mg ^ z * V2 ^ s
  have hN0_pos : 0 < N0 := by
    have : z * A ^ (z - 1) ≤ z * A ^ (z - 1) * B := Nat.le_mul_of_pos_right _ hB_pos
    dsimp [N0]; omega
  have hr_dvd_N0 : r ^ (2 * z - 1) ∣ N0 := by
    have hnat : mg ^ z * (U ^ (2 * z - 1) * n ^ (z - 1)) + mg ^ z * V2 ^ s = (A + B) ^ z := by
      rw [h2c, mul_pow, ← mul_add, hmain]
    have hN0_eq : N0 = mg ^ z * (U ^ (2 * z - 1) * n ^ (z - 1)) - A ^ z := by
      dsimp [N0]; omega
    rw [hN0_eq]
    have hr_Az : r ^ (2 * z - 1) ∣ A ^ z := by
      calc r ^ (2 * z - 1) ∣ r ^ (2 * z) := pow_dvd_pow r (by omega)
        _ = A ^ z := by rw [← pow_mul]
    have hr_U : r ^ (2 * z - 1) ∣ mg ^ z * (U ^ (2 * z - 1) * n ^ (z - 1)) := by
      rw [hU, mul_pow, mul_pow]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _) _) _
    exact Nat.dvd_sub hr_U hr_Az
  have hle_N0 : r ^ (2 * z - 1) ≤ N0 := Nat.le_of_dvd hN0_pos hr_dvd_N0
  by_cases hz_eq2 : z = 2
  · subst hz_eq2
    have hN0_lt : N0 < 3 * r ^ 2 * B := by
      have h1 : (A + B) ^ 2 - A ^ 2 = 2 * A * B + B ^ 2 := by
        have : (A + B) ^ 2 = A ^ 2 + 2 * A * B + B ^ 2 := by ring
        omega
      have hB2 : B ^ 2 < A * B := by
        rw [sq]; exact Nat.mul_lt_mul_of_pos_right hBA hB_pos
      calc N0 ≤ (A + B) ^ 2 - A ^ 2 := Nat.sub_le _ _
        _ = 2 * A * B + B ^ 2 := h1
        _ < 2 * A * B + A * B := Nat.add_lt_add_left hB2 _
        _ = 3 * r ^ 2 * B := by dsimp [A]; ring
    have hr_lt : r < 3 * B := by
      have hcmp : r ^ 2 * r < r ^ 2 * (3 * B) := by
        have h1 : r ^ (2 * 2 - 1) = r ^ 2 * r := by norm_num; ring
        have h2 : 3 * r ^ 2 * B = r ^ 2 * (3 * B) := by ring
        linarith only [hle_N0, hN0_lt, h1, h2]
      exact lt_of_mul_lt_mul_left hcmp (Nat.zero_le _)
    have hcube : r ^ 3 < 27 * B ^ 3 := by
      calc r ^ 3 < (3 * B) ^ 3 := Nat.pow_lt_pow_left hr_lt (by norm_num)
        _ = 27 * B ^ 3 := by ring
    have h4 : 4 * r ^ 3 < 27 * r ^ 2 := by
      have hmul : 4 * r ^ 3 < 27 * (B ^ 3 * 4) := by nlinarith only [hcube]
      have hn4 : 4 ≤ n ^ 2 := by nlinarith only [hn]
      have hB4 : B ^ 3 * 4 ≤ B ^ 3 * n ^ 2 := Nat.mul_le_mul_left _ hn4
      have hBA2 : B ^ 3 * n ^ 2 < r ^ 2 := by simpa [A] using hB_pow
      nlinarith only [hmul, hB4, hBA2]
    have h4r : 4 * r < 27 := by
      have : r ^ 2 * (4 * r) < r ^ 2 * 27 := by
        have h1 : r ^ 2 * (4 * r) = 4 * r ^ 3 := by ring
        have h2 : r ^ 2 * 27 = 27 * r ^ 2 := by ring
        omega
      exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
    omega
  · have hz3 : 3 ≤ z := by omega
    have h4n : 4 ^ (z - 1) ≤ n ^ (2 * (z - 1)) := by
      rw [show 2 * (z - 1) = 2 * (z - 1) by rfl, pow_mul]
      exact Nat.pow_le_pow_left (by nlinarith only [hn] : 4 ≤ n ^ 2) _
    have hineq : 4 ^ (z - 1) * r ^ (2 * z - 3) < (2 * z) ^ (2 * z - 1) := by
      by_cases hsmall : 2 * z * B < A
      · have hlin := pow_add_lt_linear hB_pos (by omega : 1 ≤ z) hsmall
        have hN0_lt : N0 < 2 * z * A ^ (z - 1) * B := by dsimp [N0]; omega
        have hAz : A ^ (z - 1) = r ^ (2 * z - 2) := by rw [← pow_mul]; congr 1; omega
        have hcmp : r ^ (2 * z - 2) * r < r ^ (2 * z - 2) * (2 * z * B) := by
          have h1 : r ^ (2 * z - 1) = r ^ (2 * z - 2) * r := by
            rw [← pow_succ, show 2 * z - 2 + 1 = 2 * z - 1 by omega]
          have h2 : 2 * z * A ^ (z - 1) * B = r ^ (2 * z - 2) * (2 * z * B) := by
            rw [hAz]; ring
          linarith only [hle_N0, hN0_lt, h1, h2]
        have hr_lt : r < 2 * z * B := lt_of_mul_lt_mul_left hcmp (Nat.zero_le _)
        have hpow := Nat.pow_lt_pow_left hr_lt (by omega : 2 * z - 1 ≠ 0)
        rw [mul_pow] at hpow
        have hfin : 4 ^ (z - 1) * r ^ (2 * z - 1) < (2 * z) ^ (2 * z - 1) * r ^ 2 := by
          calc 4 ^ (z - 1) * r ^ (2 * z - 1)
              ≤ n ^ (2 * (z - 1)) * r ^ (2 * z - 1) := Nat.mul_le_mul_right _ h4n
            _ < n ^ (2 * (z - 1)) * ((2 * z) ^ (2 * z - 1) * B ^ (2 * z - 1)) :=
              Nat.mul_lt_mul_of_pos_left hpow (pow_pos hn_pos _)
            _ = (2 * z) ^ (2 * z - 1) * (B ^ (2 * z - 1) * n ^ (2 * (z - 1))) := by ring
            _ < (2 * z) ^ (2 * z - 1) * r ^ 2 :=
              Nat.mul_lt_mul_of_pos_left hB_pow (pow_pos (by omega) _)
        rw [show r ^ (2 * z - 1) = r ^ (2 * z - 3) * r ^ 2 by rw [← pow_add]; congr 1; omega,
          ← mul_assoc] at hfin
        exact lt_of_mul_lt_mul_right hfin (Nat.zero_le _)
      · push Not at hsmall
        have hpow := Nat.pow_le_pow_left hsmall (2 * z - 1)
        rw [mul_pow] at hpow
        have hA_pow : A ^ (2 * z - 1) = r ^ (4 * z - 2) := by rw [← pow_mul]; congr 1; omega
        have hfin : 4 ^ (z - 1) * r ^ (4 * z - 2) < (2 * z) ^ (2 * z - 1) * r ^ 2 := by
          calc 4 ^ (z - 1) * r ^ (4 * z - 2)
              ≤ n ^ (2 * (z - 1)) * r ^ (4 * z - 2) := Nat.mul_le_mul_right _ h4n
            _ ≤ n ^ (2 * (z - 1)) * ((2 * z) ^ (2 * z - 1) * B ^ (2 * z - 1)) :=
              Nat.mul_le_mul_left _ (hA_pow ▸ hpow)
            _ = (2 * z) ^ (2 * z - 1) * (B ^ (2 * z - 1) * n ^ (2 * (z - 1))) := by ring
            _ < (2 * z) ^ (2 * z - 1) * r ^ 2 :=
              Nat.mul_lt_mul_of_pos_left hB_pow (pow_pos (by omega) _)
        have hle : 4 ^ (z - 1) * r ^ (2 * z - 3) * r ^ 2 ≤ 4 ^ (z - 1) * r ^ (4 * z - 2) := by
          rw [mul_assoc, ← pow_add]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
        exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hle hfin) (Nat.zero_le _)
    by_contra hgt; push Not at hgt
    have h10 : 10 ^ (2 * z - 3) ≤ r ^ (2 * z - 3) := Nat.pow_le_pow_left hgt _
    have hbad : (2 * z) ^ (2 * z - 1) ≤ 4 ^ (z - 1) * 10 ^ (2 * z - 3) := by
      interval_cases z <;> norm_num
    have hmul : 4 ^ (z - 1) * 10 ^ (2 * z - 3) ≤ 4 ^ (z - 1) * r ^ (2 * z - 3) :=
      Nat.mul_le_mul_left _ h10
    omega

private lemma scaled_85s_r_le {a b c n s U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs3 : s ≤ 3)
    (hr : ScaledReduced a b c n 8 5 s U V1 V2) :
    ∃ g r s0 : ℕ,
      (g = 1 ∨ g = 2) ∧ 1 ≤ s0 ∧ s0 < r ∧ r ≤ 9 ∧ r.Coprime s0 ∧
      c + V1 * V2 = g * r ^ 2 ∧ c - V1 * V2 = g * s0 ^ 2 ∧ U = g * r * s0 := by
  obtain ⟨g, r, s0, hg, hs01, hs0r, hcop_rs, hadd, hsub, hU, hprimUV⟩ := scaled_pyth_param hp hr
  refine ⟨g, r, s0, hg, hs01, hs0r, ?_, hcop_rs, hadd, hsub, hU⟩
  set V := V1 * V2
  set A := r ^ 2
  set B := s0 ^ 2
  set mg := 2 / g
  have hV_lt_c : V < c := (Elementary.pyth_bounds hprimUV).2.2.2.2.2
  have hB1' : 1 ≤ B := by dsimp [B]; nlinarith only [hs01]
  have h2c : A + B = mg * c := by rcases hg with rfl | rfl <;> (dsimp [A, B, mg]; omega)
  have h2V : A - B = mg * V := by rcases hg with rfl | rfl <;> (dsimp [A, B, mg]; omega)
  have hBA : B < A := Nat.pow_lt_pow_left hs0r (by norm_num)
  have hA_ge4 : 4 ≤ A := by
    have : 2 ≤ r := by omega
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ r ^ 2 := Nat.pow_le_pow_left this 2
  have hA_pos : 0 < A := by omega
  have hmg_le2 : mg ≤ 2 := by rcases hg with rfl | rfl <;> decide
  have hmg_pos : 0 < mg := by rcases hg with rfl | rfl <;> decide
  have hmain : U ^ 8 * n ^ 3 + V2 ^ s = c ^ 5 := hr.heq
  have hB4n3 : B ^ 4 * n ^ 3 < A := by
    have h1 : U ^ 8 * n ^ 3 < c ^ 5 := by have : 0 < V2 ^ s := pow_pos hr.hV2_pos s; omega
    have hc_le : c < g * A := by rcases hg with rfl | rfl <;> omega
    have h2 : (g * r * s0) ^ 8 * n ^ 3 < (g * A) ^ 5 :=
      lt_of_lt_of_le (hU ▸ h1) (Nat.pow_le_pow_left hc_le.le 5)
    have h3 : g ^ 5 * (s0 ^ 8 * n ^ 3) * r ^ 8 < g ^ 5 * r ^ 2 * r ^ 8 := by
      have hg58 : g ^ 5 ≤ g ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
      calc g ^ 5 * (s0 ^ 8 * n ^ 3) * r ^ 8
          ≤ g ^ 8 * (s0 ^ 8 * n ^ 3) * r ^ 8 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg58)
        _ = (g * r * s0) ^ 8 * n ^ 3 := by ring
        _ < (g * A) ^ 5 := h2
        _ = g ^ 5 * r ^ 2 * r ^ 8 := by dsimp [A]; ring
    have hsr : s0 ^ 8 * n ^ 3 < r ^ 2 :=
      lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_right h3 (Nat.zero_le _)) (Nat.zero_le _)
    have : B ^ 4 = s0 ^ 8 := by dsimp [B]; ring
    rwa [this]
  have hmgV2_lt : 2 * mg * V2 < A := by
    have hV2_le : 2 * V2 ≤ V := by
      calc 2 * V2 ≤ V1 * V2 := Nat.mul_le_mul_right V2 hr.hV1_gt
        _ = V := rfl
    have : 2 * mg * V2 ≤ mg * V := by
      calc 2 * mg * V2 = mg * (2 * V2) := by ring
        _ ≤ mg * V := Nat.mul_le_mul_left mg hV2_le
    omega
  have hV2_bd : mg ^ 5 * V2 ^ s < 10 * A ^ 3 := by
    have h1 : (2 * mg * V2) ^ s < A ^ s := Nat.pow_lt_pow_left hmgV2_lt (by have := hr.hs_pos; omega)
    have hsplit : mg ^ 5 = mg ^ (5 - s) * mg ^ s := by rw [← pow_add]; congr 1; omega
    have h2s : 2 ^ s * (mg ^ 5 * V2 ^ s) < 2 ^ (5 - s) * A ^ s := by
      calc 2 ^ s * (mg ^ 5 * V2 ^ s)
          = mg ^ (5 - s) * (2 * mg * V2) ^ s := by rw [hsplit, mul_pow, mul_pow]; ring
        _ < mg ^ (5 - s) * A ^ s := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
        _ ≤ 2 ^ (5 - s) * A ^ s := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmg_le2 _)
    have hA2 : 16 ≤ A ^ 2 := by nlinarith only [hA_ge4]
    have hcmp : 2 ^ (5 - s) * A ^ s ≤ 2 ^ s * (10 * A ^ 3) := by
      interval_cases s
      · show 16 * A ^ 1 ≤ 2 * (10 * A ^ 3)
        calc 16 * A ^ 1 = 16 * A := by ring
          _ ≤ A ^ 2 * A := Nat.mul_le_mul_right A hA2
          _ = A ^ 3 := by ring
          _ ≤ 2 * (10 * A ^ 3) := by omega
      · show 8 * A ^ 2 ≤ 4 * (10 * A ^ 3)
        calc 8 * A ^ 2 ≤ 40 * (1 * A ^ 2) := by omega
          _ ≤ 40 * (A * A ^ 2) := Nat.mul_le_mul_left 40 (Nat.mul_le_mul_right _ (by omega))
          _ = 4 * (10 * A ^ 3) := by ring
      · show 4 * A ^ 3 ≤ 8 * (10 * A ^ 3)
        omega
    exact lt_of_mul_lt_mul_left (lt_of_lt_of_le h2s hcmp) (Nat.zero_le _)
  set S_tail := 10 * A ^ 3 * B ^ 2 + 10 * A ^ 2 * B ^ 3 + 5 * A * B ^ 4 + B ^ 5
  have hbin : (A + B) ^ 5 = A ^ 5 + 5 * A ^ 4 * B + S_tail := by dsimp [S_tail]; ring
  set N0 := S_tail - mg ^ 5 * V2 ^ s
  have hN0_pos : 0 < N0 := by
    have hB1 : 1 ≤ B ^ 2 := by nlinarith only [hB1']
    have : 10 * A ^ 3 ≤ 10 * A ^ 3 * B ^ 2 := Nat.le_mul_of_pos_right _ hB1
    dsimp [N0, S_tail]; omega
  have hN0_lt : N0 < 26 * A ^ 3 * B ^ 2 := by
    have h1 : A ^ 2 * B ^ 3 ≤ A ^ 3 * B ^ 2 := by nlinarith only [hBA, show 0 ≤ A ^ 2 * B ^ 2 by positivity]
    have h2 : A * B ^ 4 ≤ A ^ 3 * B ^ 2 := by
      have : B ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left hBA.le 2
      nlinarith only [this, show 0 ≤ A * B ^ 2 by positivity]
    have h3 : B ^ 5 ≤ A ^ 3 * B ^ 2 := by
      have : B ^ 3 ≤ A ^ 3 := Nat.pow_le_pow_left hBA.le 3
      nlinarith only [this, show 0 ≤ B ^ 2 by positivity]
    have h1' : 10 * A ^ 2 * B ^ 3 ≤ 10 * A ^ 3 * B ^ 2 := by
      rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left 10 h1
    have h2' : 5 * A * B ^ 4 ≤ 5 * A ^ 3 * B ^ 2 := by
      rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left 5 h2
    have hSt : S_tail ≤ 26 * A ^ 3 * B ^ 2 := by
      dsimp [S_tail]
      calc 10 * A ^ 3 * B ^ 2 + 10 * A ^ 2 * B ^ 3 + 5 * A * B ^ 4 + B ^ 5
          ≤ 10 * A ^ 3 * B ^ 2 + 10 * A ^ 3 * B ^ 2 + 5 * A ^ 3 * B ^ 2 + A ^ 3 * B ^ 2 := by omega
        _ = 26 * A ^ 3 * B ^ 2 := by ring
    have hmg_pos' : 0 < mg ^ 5 * V2 ^ s := mul_pos (pow_pos hmg_pos 5) (pow_pos hr.hV2_pos s)
    have hN0_lt_St : N0 < S_tail := by dsimp [N0]; omega
    exact lt_of_lt_of_le hN0_lt_St hSt
  have hr_dvd_N0 : r ^ 8 ∣ N0 := by
    have hnat : mg ^ 5 * (U ^ 8 * n ^ 3) + mg ^ 5 * V2 ^ s = (A + B) ^ 5 := by
      rw [h2c, mul_pow, ← mul_add, hmain]
    have hN0_eq : N0 = mg ^ 5 * (U ^ 8 * n ^ 3) - (A ^ 5 + 5 * A ^ 4 * B) := by
      dsimp [N0]; omega
    rw [hN0_eq]
    have hr_U : r ^ 8 ∣ mg ^ 5 * (U ^ 8 * n ^ 3) := by
      rw [hU, mul_pow, mul_pow]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _) _) _
    have hr_A : r ^ 8 ∣ A ^ 5 + 5 * A ^ 4 * B := by
      have : A ^ 5 + 5 * A ^ 4 * B = r ^ 8 * (A + 5 * B) := by dsimp [A]; ring
      rw [this]; exact dvd_mul_right _ _
    exact Nat.dvd_sub hr_U hr_A
  have hle_N0 : r ^ 8 ≤ N0 := Nat.le_of_dvd hN0_pos hr_dvd_N0
  have hr2_lt : r ^ 2 < 26 * B ^ 2 := by
    have hcmp : r ^ 6 * r ^ 2 < r ^ 6 * (26 * B ^ 2) := by
      have h1 : r ^ 8 = r ^ 6 * r ^ 2 := by ring
      have h2 : 26 * A ^ 3 * B ^ 2 = r ^ 6 * (26 * B ^ 2) := by dsimp [A]; ring
      linarith only [hle_N0, hN0_lt, h1, h2]
    exact lt_of_mul_lt_mul_left hcmp (Nat.zero_le _)
  have hr4_lt : r ^ 4 < 676 * B ^ 4 := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ < (26 * B ^ 2) ^ 2 := Nat.pow_lt_pow_left hr2_lt (by norm_num)
      _ = 676 * B ^ 4 := by ring
  have h8 : 8 * r ^ 4 < 676 * r ^ 2 := by
    have hmul : 8 * r ^ 4 < 676 * (B ^ 4 * 8) := by nlinarith only [hr4_lt]
    have hn8 : 8 ≤ n ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
    have hB8 : B ^ 4 * 8 ≤ B ^ 4 * n ^ 3 := Nat.mul_le_mul_left _ hn8
    have hBA2 : B ^ 4 * n ^ 3 < r ^ 2 := by simpa [A] using hB4n3
    nlinarith only [hmul, hB8, hBA2]
  have h8r2 : 8 * r ^ 2 < 676 := by
    have : r ^ 2 * (8 * r ^ 2) < r ^ 2 * 676 := by
      have h1 : r ^ 2 * (8 * r ^ 2) = 8 * r ^ 4 := by ring
      have h2 : r ^ 2 * 676 = 676 * r ^ 2 := by ring
      omega
    exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
  nlinarith only [h8r2]

/-! ## 4. Exact integer `e`-th root (pure kernel binary search) -/

private def exactRootAux (x e lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
    if lo ≥ hi then lo
    else
      let mid := (lo + hi + 1) / 2
      if mid ^ e ≤ x then exactRootAux x e mid hi fuel
      else exactRootAux x e lo (mid - 1) fuel

private lemma exactRootAux_spec (x e : ℕ) (he : 0 < e) :
    ∀ fuel lo hi m : ℕ, lo ≤ m → m ≤ hi → hi - lo < 2 ^ fuel → m ^ e = x →
      exactRootAux x e lo hi fuel = m := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi m hlo hhi hspan _
    simp only [pow_zero] at hspan
    have : lo = m := by omega
    simp [exactRootAux, this]
  | succ f ih =>
    intro lo hi m hlo hhi hspan hme
    unfold exactRootAux
    by_cases hge : lo ≥ hi
    · rw [if_pos hge]; omega
    · rw [if_neg hge]
      set mid := (lo + hi + 1) / 2
      have hmid_lo : lo < mid := by omega
      have hmid_hi : mid ≤ hi := by omega
      by_cases hpow : mid ^ e ≤ x
      · rw [if_pos hpow]
        have hmid_le_m : mid ≤ m := by
          by_contra hgt; push Not at hgt
          have : m ^ e < mid ^ e := Nat.pow_lt_pow_left hgt he.ne'
          omega
        refine ih mid hi m hmid_le_m hhi ?_ hme
        rw [pow_succ] at hspan; omega
      · rw [if_neg hpow]
        have hm_lt_mid : m < mid := by
          by_contra hge'; push Not at hge'
          have : mid ^ e ≤ m ^ e := Nat.pow_le_pow_left hge' e
          omega
        refine ih lo (mid - 1) m hlo (by omega) ?_ hme
        rw [pow_succ] at hspan; omega

private def exactRoot (x e : ℕ) : ℕ :=
  exactRootAux x e 0 x 40

private lemma exactRoot_eq {x e m : ℕ} (he : 0 < e) (hx_lt : x < 2 ^ 40) (hme : m ^ e = x) :
    exactRoot x e = m := by
  have hm_le : m ≤ x := by
    rw [← hme]
    exact Nat.le_self_pow he.ne' m
  exact exactRootAux_spec x e he 40 0 x m (Nat.zero_le m) hm_le (by omega) hme

/-! ## 5. Pure kernel verification of all 18 `rK18` signatures -/

private def checkOneV1 (K z s c V U V1 : ℕ) : Bool :=
  if V1 < 2 || V % V1 != 0 then true
  else
    let V2 := V / V1
    if Nat.gcd V1 V2 != 1 then true
    else
      let n := exactRoot (V1 ^ s) (z - s)
      if n < 2 || n ^ (z - s) != V1 ^ s then true
      else U ^ K * n ^ (K - z) + V2 ^ s != c ^ z

private def checkDivsAux (K z s c V U d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > V then true
    else
      let ok := if V % d == 0 then checkOneV1 K z s c V U d && checkOneV1 K z s c V U (V / d) else true
      ok && checkDivsAux K z s c V U (d + 1) fuel

private lemma checkDivs_sound {K z s c V U V1 : ℕ}
    (hV_pos : 0 < V) (hV1_pos : 1 ≤ V1) (hV1_dvd : V1 ∣ V) (hV_le : V ≤ 162)
    (hok : checkDivsAux K z s c V U 1 14 = true) :
    checkOneV1 K z s c V U V1 = true := by
  obtain ⟨V2, hVeq⟩ := hV1_dvd
  have hcheck : ∀ d : ℕ, 1 ≤ d → d ≤ 14 → d * d ≤ V → V % d = 0 →
      checkOneV1 K z s c V U d = true ∧ checkOneV1 K z s c V U (V / d) = true := by
    have hstep : ∀ fuel a : ℕ, a + fuel = 15 → checkDivsAux K z s c V U a fuel = true →
        ∀ d, a ≤ d → d * d ≤ V → V % d = 0 →
          checkOneV1 K z s c V U d = true ∧ checkOneV1 K z s c V U (V / d) = true := by
      intro fuel
      induction fuel with
      | zero =>
        intro a ha _ d had hsq _
        have : 15 ≤ d := by omega
        nlinarith only [this, hsq, hV_le]
      | succ f ih =>
        intro a ha haux d had hsq hmod
        unfold checkDivsAux at haux
        by_cases hgt : a * a > V
        · nlinarith only [had, hsq, hgt]
        · rw [if_neg hgt, Bool.and_eq_true] at haux
          by_cases heq : d = a
          · subst heq
            have hp := haux.1
            rw [if_pos (by simp [hmod]), Bool.and_eq_true] at hp
            exact hp
          · exact ih (a + 1) (by omega) haux.2 d (by omega) hsq hmod
    intro d hd1 _ hsq hmod
    exact hstep 14 1 (by omega) hok d hd1 hsq hmod
  by_cases hle : V1 ≤ V2
  · have hsq : V1 * V1 ≤ V := by rw [hVeq]; exact Nat.mul_le_mul_left V1 hle
    have h14 : V1 ≤ 14 := by nlinarith only [hsq, hV_le]
    exact (hcheck V1 hV1_pos h14 hsq (Nat.mod_eq_zero_of_dvd ⟨V2, hVeq⟩)).1
  · push Not at hle
    have hV2_pos : 1 ≤ V2 := by
      rcases Nat.eq_zero_or_pos V2 with rfl | h
      · simp at hVeq; omega
      · exact h
    have hsq : V2 * V2 ≤ V := by rw [hVeq]; exact Nat.mul_le_mul_right V2 hle.le
    have h14 : V2 ≤ 14 := by nlinarith only [hsq, hV_le]
    have hmod : V % V2 = 0 := Nat.mod_eq_zero_of_dvd ⟨V1, by rw [hVeq, mul_comm]⟩
    have hdiv : V / V2 = V1 := by
      rw [hVeq, mul_comm, Nat.mul_div_cancel_left _ (by omega)]
    rw [← hdiv]
    exact (hcheck V2 hV2_pos h14 hsq hmod).2

private def checkOneSig (K z s : ℕ) : Bool :=
  (List.range 8).all fun ri =>
    let r := ri + 2
    (List.range (r - 1)).all fun si =>
      let s0 := si + 1
      if Nat.gcd r s0 != 1 then true
      else
        let ok1 :=
          if (r + s0) % 2 == 0 then
            checkDivsAux K z s ((r * r + s0 * s0) / 2) ((r * r - s0 * s0) / 2) (r * s0) 1 14
          else true
        let ok2 := checkDivsAux K z s (r * r + s0 * s0) (r * r - s0 * s0) (2 * r * s0) 1 14
        ok1 && ok2

private def checkScaledRK18 : Bool :=
  Reduction.rK18.all fun ⟨K, z, s⟩ => checkOneSig K z s

private theorem checkScaledRK18_true : checkScaledRK18 = true := by
  decide

/-- **Lemma 140.2**: all 18 scaled signatures in `Reduction.rK18` (including all `z = 2`
    signatures for `n ≥ 2`!) are eliminated unconditionally. -/
theorem scaled_rK18_elim {a b c n K z s U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n)
    (hr : ScaledReduced a b c n K z s U V1 V2)
    (hmem : (K, z, s) ∈ Reduction.rK18) : False := by
  have hinfo : (2 ≤ z ∧ z ≤ 6 ∧ 1 ≤ s ∧ s < z) ∧ (K = 2 * z - 1 ∨ (K = 8 ∧ z = 5 ∧ s ≤ 3)) := by
    have hm := hmem
    unfold Reduction.rK18 Reduction.all55 at hm
    rw [List.mem_filter] at hm
    refine ⟨?_, of_decide_eq_true hm.2⟩
    have hm1 := hm.1
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at hm1
    obtain ⟨z', ⟨a, ha, rfl⟩, s', ⟨b, hb, rfl⟩, K', ⟨c, hc, rfl⟩, hK, hz, hs⟩ := hm1
    omega
  obtain ⟨⟨hz2, hz6, hs1, hsz⟩, hcase⟩ := hinfo
  have hbound : ∃ g r s0 : ℕ,
      (g = 1 ∨ g = 2) ∧ 1 ≤ s0 ∧ s0 < r ∧ r ≤ 9 ∧ r.Coprime s0 ∧
      c + V1 * V2 = g * r ^ 2 ∧ c - V1 * V2 = g * s0 ^ 2 ∧ U = g * r * s0 := by
    rcases hcase with rfl | ⟨rfl, rfl, hs3⟩
    · exact scaled_2z_sub_1_r_le hp hn hz2 hz6 hr
    · exact scaled_85s_r_le hp hn hs1 hs3 hr
  obtain ⟨g, r, s0, hg, hs01, hs0r, hr9, hcop_rs, hadd, hsub, hU⟩ := hbound
  set V := V1 * V2
  have hV_le : V ≤ 162 := by
    rcases hg with rfl | rfl <;> nlinarith only [hadd, hsub, hr9]
  have hV1_le : V1 ≤ V := Nat.le_mul_of_pos_right V1 hr.hV2_pos
  have hV1_pow_lt : V1 ^ s < 2 ^ 40 := by
    calc V1 ^ s ≤ 162 ^ s := Nat.pow_le_pow_left (hV1_le.trans hV_le) s
      _ ≤ 162 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ < 2 ^ 40 := by norm_num
  have hn_root : exactRoot (V1 ^ s) (z - s) = n :=
    exactRoot_eq (by omega) hV1_pow_lt hr.hV1_eq.symm
  have hcheck := checkScaledRK18_true
  unfold checkScaledRK18 at hcheck
  rw [List.all_eq_true] at hcheck
  have hsig := hcheck (K, z, s) hmem
  unfold checkOneSig at hsig
  simp only [List.all_eq_true, List.mem_range] at hsig
  have hrow := hsig (r - 2) (by omega) (s0 - 1) (by omega)
  simp only [show r - 2 + 2 = r by omega, show s0 - 1 + 1 = s0 by omega,
    hcop_rs.gcd_eq_one, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrow
  have hV_lt_c : V < c := by
    have ⟨_, _, _, _, hac, hbc⟩ := pyth_bounds hp
    dsimp [V]
    rcases hr.uv_perm with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> assumption
  have huse : ∀ c' V' U' : ℕ, c' = c → V' = V → U' = U →
      checkDivsAux K z s c' V' U' 1 14 = true → False := by
    rintro _ _ _ rfl rfl rfl haux
    have hone := checkDivs_sound (mul_pos (by have := hr.hV1_gt; omega) hr.hV2_pos)
      (by have := hr.hV1_gt; omega) ⟨V2, rfl⟩ hV_le haux
    unfold checkOneV1 at hone
    dsimp only [V] at hone
    have hmod : (V1 * V2) % V1 = 0 := Nat.mod_eq_zero_of_dvd ⟨V2, rfl⟩
    have hdiv : (V1 * V2) / V1 = V2 := Nat.mul_div_cancel_left V2 (by have := hr.hV1_gt; omega)
    have hgcd_v : Nat.gcd V1 V2 = 1 := hr.cop_V1_V2.gcd_eq_one
    have hcond1 : (decide (V1 < 2) || ((V1 * V2) % V1 != 0)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
      exact ⟨by have := hr.hV1_gt; omega, hmod⟩
    rw [if_neg (by rw [hcond1]; decide)] at hone
    simp only [hdiv, hgcd_v, hn_root, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hone
    have hcond2 : (decide (n < 2) || (n ^ (z - s) != V1 ^ s)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
      exact ⟨by omega, hr.hV1_eq.symm⟩
    rw [if_neg (by rw [hcond2]; decide)] at hone
    simp only [bne_iff_ne, ne_eq] at hone
    exact hone hr.heq
  rcases hg with rfl | rfl
  · have hpar : (r + s0) % 2 = 0 := by
      have hsq : (r ^ 2 + s0 ^ 2) % 2 = 0 := by
        have : r ^ 2 + s0 ^ 2 = 2 * c := by omega
        omega
      have hr2 : r ^ 2 % 2 = r % 2 := by
        rw [sq, Nat.mul_mod]; have := Nat.mod_lt r (by omega : 0 < 2)
        interval_cases r % 2 <;> norm_num
      have hs2 : s0 ^ 2 % 2 = s0 % 2 := by
        rw [sq, Nat.mul_mod]; have := Nat.mod_lt s0 (by omega : 0 < 2)
        interval_cases s0 % 2 <;> norm_num
      omega
    have h1 := hrow.1
    rw [if_pos (by simp [hpar])] at h1
    exact huse _ _ _ (by rw [← sq, ← sq]; omega) (by rw [← sq, ← sq]; omega)
      (by linarith only [hU]) h1
  · exact huse _ _ _ (by rw [← sq, ← sq]; omega) (by rw [← sq, ← sq]; omega)
      (by linarith only [hU]) hrow.2

end Jesmanowicz.ScaledElementary
