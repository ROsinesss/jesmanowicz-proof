import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic
import Jesmanowicz.Elementary

/-!
# Primitive Elementary Bounds (Parametrization, Lemma 2.1 / §53.1, Lemma 2.3)

Proves (100% unconditionally, ONLY standard Lean axioms `[propext, Classical.choice, Quot.sound]`):
1. `pyth_param`: canonical `(g, r, s0)` parametrization of any primitive Pythagorean triple;
2. `pow_add_lt_linear`: elementary pure-`ℕ` upper bound `(A+B)^z < A^z + 2*z*A^(z-1)*B`;
3. **Lemma 2.1 (§53.1)**:
   - `primitive_sec53_bound_small_h`: `s < z ∧ 2*(z-s)+2 ≤ K → c < 2^(z-s+1) * Nat.choose z (z-s)`;
   - `primitive_sec53_bound_large_s`: `z < 2*s → c^2 < 2^(3*z-1)`;
   - `primitive_sec53_c_le_7168`: for `3 ≤ z ≤ 8`, either condition implies `c ≤ 7168`;
4. **Lemma 2.3**: `primitive_K_eq_2z_sub_1_bound` (`r^(2*z-3) < (2*z)^(2*z-1)`) and
   `primitive_K_eq_2z_sub_1_elim_3_to_8` (pure kernel `decide` over `r ≤ 24`);
5. `small13`: the exact 13 intermediate `n = 1` signatures left for Package 2 char-0 Bézout certs.

There are NO `sorry`s, NO `admit`s, NO custom `axiom`s, and NO `native_decide` anywhere in this file.
-/

set_option autoImplicit false

namespace Jesmanowicz.PrimitiveElementary

open Polynomial

/-! ## 1. Primitive Pythagorean triple parametrization -/

private lemma coprime_mul_eq_sq {A B W : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hcop : A.Coprime B) (heq : A * B = W ^ 2) :
    ∃ r s0 : ℕ, A = r ^ 2 ∧ B = s0 ^ 2 := by
  have heven_A : ∀ p : ℕ, 2 ∣ A.factorization p := by
    intro p
    by_cases pp : p.Prime
    · by_cases hpa : p ∣ A
      · have hnb : ¬ p ∣ B := fun hpb => pp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
        have hfb : B.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnb
        have h1 := congrArg (fun k => k.factorization p) heq
        rw [Nat.factorization_mul hA.ne' hB.ne', Finsupp.add_apply, hfb, add_zero,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h1
        exact ⟨W.factorization p, h1⟩
      · simp [Nat.factorization_eq_zero_of_not_dvd hpa]
    · simp [Nat.factorization_eq_zero_of_not_prime _ pp]
  have heven_B : ∀ p : ℕ, 2 ∣ B.factorization p := by
    intro p
    by_cases pp : p.Prime
    · by_cases hpb : p ∣ B
      · have hna : ¬ p ∣ A := fun hpa => pp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
        have hfa : A.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hna
        have h1 := congrArg (fun k => k.factorization p) heq
        rw [Nat.factorization_mul hA.ne' hB.ne', Finsupp.add_apply, hfa, zero_add,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h1
        exact ⟨W.factorization p, h1⟩
      · simp [Nat.factorization_eq_zero_of_not_dvd hpb]
    · simp [Nat.factorization_eq_zero_of_not_prime _ pp]
  have hmk : ∀ N : ℕ, 0 < N → (∀ p, 2 ∣ N.factorization p) → ∃ r : ℕ, N = r ^ 2 := by
    intro N hN hev
    classical
    refine ⟨∏ p ∈ N.primeFactors, p ^ (N.factorization p / 2), ?_⟩
    rw [← Finset.prod_pow]
    have hfull : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
      rw [← Nat.support_factorization]
      exact (Nat.prod_factorization_pow_eq_self hN.ne').symm
    conv_lhs => rw [hfull]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, Nat.div_mul_cancel (hev p)]
  obtain ⟨r, hr⟩ := hmk A hA heven_A
  obtain ⟨s0, hs0⟩ := hmk B hB heven_B
  exact ⟨r, s0, hr, hs0⟩

/-- Canonical parametrization of any primitive Pythagorean triple `(U, V, c)`:
    `c + V = g * r^2`, `c - V = g * s0^2`, `U = g * r * s0` with `g ∈ {1, 2}`. -/
theorem pyth_param {U V c : ℕ} (hp : Elementary.PythPrim U V c) :
    ∃ g r s0 : ℕ,
      (g = 1 ∨ g = 2) ∧ 1 ≤ s0 ∧ s0 < r ∧ r.Coprime s0 ∧
      c + V = g * r ^ 2 ∧ c - V = g * s0 ^ 2 ∧ U = g * r * s0 := by
  have ⟨hU3, hV3, hc5, _, _, hVc⟩ := Elementary.pyth_bounds hp
  have ⟨_, hVc_cop⟩ := Elementary.pyth_coprime_c hp
  have ⟨hc_odd, hpar⟩ := Elementary.pyth_parity hp
  have hpyth := hp.2.2.2.2
  have hprod : (c + V) * (c - V) = U ^ 2 := by
    zify [hVc.le]
    have hpz : (U : ℤ) ^ 2 + (V : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast hpyth
    nlinarith only [hpz]
  rcases hpar with ⟨hU_odd, h4V⟩ | ⟨h4U, hV_odd⟩
  · -- g = 1: c + V and c - V are odd and coprime
    have hV_even : V % 2 = 0 := by omega
    have hcop_AB : (c + V).Coprime (c - V) := by
      apply Nat.coprime_of_dvd
      intro p pp h1 h2
      have h2c : p ∣ 2 * c := by
        have : 2 * c = (c + V) + (c - V) := by omega
        rw [this]; exact dvd_add h1 h2
      have h2V : p ∣ 2 * V := by
        have : 2 * V = (c + V) - (c - V) := by omega
        rw [this]; exact Nat.dvd_sub h1 h2
      have hp_ne2 : p ≠ 2 := by
        rintro rfl
        have : (c + V) % 2 = 0 := Nat.mod_eq_zero_of_dvd h1
        omega
      have hp_cop2 : p.Coprime 2 := (Nat.coprime_primes pp Nat.prime_two).mpr hp_ne2
      have hpc : p ∣ c := hp_cop2.dvd_of_dvd_mul_left h2c
      have hpV : p ∣ V := hp_cop2.dvd_of_dvd_mul_left h2V
      exact pp.not_dvd_one (hVc_cop.gcd_eq_one ▸ Nat.dvd_gcd hpV hpc)
    obtain ⟨r, s0, hr, hs0⟩ := coprime_mul_eq_sq (by omega) (by omega) hcop_AB hprod
    have hcop_rs : r.Coprime s0 := by
      apply Nat.coprime_of_dvd
      intro p pp hpr hps
      exact pp.not_dvd_one (hcop_AB.gcd_eq_one ▸
        Nat.dvd_gcd (hr ▸ dvd_pow hpr (by norm_num)) (hs0 ▸ dvd_pow hps (by norm_num)))
    have hs0_pos : 1 ≤ s0 := by
      rcases Nat.eq_zero_or_pos s0 with rfl | h
      · simp at hs0; omega
      · exact h
    have hs0_lt : s0 < r := by
      by_contra hge; push Not at hge
      have := Nat.pow_le_pow_left hge 2
      omega
    have hU_eq : U = r * s0 := by
      have hsq : U ^ 2 = (r * s0) ^ 2 := by
        rw [← hprod, hr, hs0, mul_pow]
      exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp hsq
    exact ⟨1, r, s0, Or.inl rfl, hs0_pos, hs0_lt, hcop_rs, by simpa using hr,
      by simpa using hs0, by simpa using hU_eq⟩
  · -- g = 2: c + V = 2*A, c - V = 2*B, A and B are coprime
    have hA_eq : 2 * ((c + V) / 2) = c + V := by omega
    have hB_eq : 2 * ((c - V) / 2) = c - V := by omega
    set A := (c + V) / 2
    set B := (c - V) / 2
    have hcop_AB : A.Coprime B := by
      apply Nat.coprime_of_dvd
      intro p pp h1 h2
      have hpc : p ∣ c := by
        have : c = A + B := by omega
        rw [this]; exact dvd_add h1 h2
      have hpV : p ∣ V := by
        have : V = A - B := by omega
        rw [this]; exact Nat.dvd_sub h1 h2
      exact pp.not_dvd_one (hVc_cop.gcd_eq_one ▸ Nat.dvd_gcd hpV hpc)
    have hU2_eq : 2 * (U / 2) = U := by omega
    have hprod' : A * B = (U / 2) ^ 2 := by
      have h4 : 4 * (A * B) = 4 * (U / 2) ^ 2 := by
        have h1 : (2 * A) * (2 * B) = (2 * (U / 2)) ^ 2 := by rw [hA_eq, hB_eq, hU2_eq]; exact hprod
        linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 4) h4
    obtain ⟨r, s0, hr, hs0⟩ := coprime_mul_eq_sq (by omega) (by omega) hcop_AB hprod'
    have hcop_rs : r.Coprime s0 := by
      apply Nat.coprime_of_dvd
      intro p pp hpr hps
      exact pp.not_dvd_one (hcop_AB.gcd_eq_one ▸
        Nat.dvd_gcd (hr ▸ dvd_pow hpr (by norm_num)) (hs0 ▸ dvd_pow hps (by norm_num)))
    have hs0_pos : 1 ≤ s0 := by
      rcases Nat.eq_zero_or_pos s0 with rfl | h
      · simp at hs0; omega
      · exact h
    have hs0_lt : s0 < r := by
      by_contra hge; push Not at hge
      have := Nat.pow_le_pow_left hge 2
      omega
    have hU_eq : U = 2 * r * s0 := by
      have hsq : U ^ 2 = (2 * r * s0) ^ 2 := by
        rw [← hprod, ← hA_eq, ← hB_eq, hr, hs0]; ring
      exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp hsq
    exact ⟨2, r, s0, Or.inr rfl, hs0_pos, hs0_lt, hcop_rs,
      by omega, by omega, hU_eq⟩

/-! ## 2. Pure-`ℕ` linear binomial bound -/

/-- If `0 < B`, `1 ≤ z`, and `2 * z * B < A`, then `(A + B)^z < A^z + 2*z*A^(z-1)*B`. -/
lemma pow_add_lt_linear {A B z : ℕ} (hB : 0 < B) (hz : 1 ≤ z) (hAB : 2 * z * B < A) :
    (A + B) ^ z < A ^ z + 2 * z * A ^ (z - 1) * B := by
  induction z with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp; omega
    · have hn1 : 1 ≤ n := by omega
      have hABn : 2 * n * B < A := by nlinarith only [hAB]
      have hIH := ih hn1 hABn
      have hApos : 0 < A := by omega
      have hpowA : A * A ^ (n - 1) = A ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel hn1]
      have hmul : (A + B) ^ (n + 1) < (A ^ n + 2 * n * A ^ (n - 1) * B) * (A + B) := by
        rw [pow_succ]
        exact Nat.mul_lt_mul_of_pos_right hIH (by omega)
      have htail : 2 * n * A ^ (n - 1) * B * B < A ^ n * B := by
        calc 2 * n * A ^ (n - 1) * B * B
            = (2 * n * B) * (A ^ (n - 1) * B) := by ring
          _ < A * (A ^ (n - 1) * B) := Nat.mul_lt_mul_of_pos_right hABn (by positivity)
          _ = (A * A ^ (n - 1)) * B := by ring
          _ = A ^ n * B := by rw [hpowA]
      have hexp : (A ^ n + 2 * n * A ^ (n - 1) * B) * (A + B) =
          A ^ (n + 1) + (2 * n + 1) * A ^ n * B + 2 * n * A ^ (n - 1) * B * B := by
        calc (A ^ n + 2 * n * A ^ (n - 1) * B) * (A + B)
            = A ^ n * A + A ^ n * B + 2 * n * (A * A ^ (n - 1)) * B + 2 * n * A ^ (n - 1) * B * B := by ring
          _ = A ^ n * A + A ^ n * B + 2 * n * A ^ n * B + 2 * n * A ^ (n - 1) * B * B := by rw [hpowA]
          _ = A ^ (n + 1) + (2 * n + 1) * A ^ n * B + 2 * n * A ^ (n - 1) * B * B := by rw [pow_succ]; ring
      have hfin : A ^ (n + 1) + (2 * n + 1) * A ^ n * B + 2 * n * A ^ (n - 1) * B * B <
          A ^ (n + 1) + 2 * (n + 1) * A ^ n * B := by
        calc A ^ (n + 1) + (2 * n + 1) * A ^ n * B + 2 * n * A ^ (n - 1) * B * B
            < A ^ (n + 1) + (2 * n + 1) * A ^ n * B + A ^ n * B := Nat.add_lt_add_left htail _
          _ = A ^ (n + 1) + 2 * (n + 1) * A ^ n * B := by ring
      have : n + 1 - 1 = n := by omega
      rw [this]
      exact lt_trans hmul (by rwa [hexp])

/-! ## 3. Lemma 2.1 (Self-Contained §53.1) -/

private def qCoeff (z s i : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (i + 1), Nat.choose z k * Nat.choose (s - 1 + (i - k)) (i - k)

private lemma qCoeff_pos {z s i : ℕ} : 1 ≤ qCoeff z s i := by
  unfold qCoeff
  have hmem : 0 ∈ Finset.range (i + 1) := Finset.mem_range.mpr (by omega)
  have h1 := Finset.single_le_sum
    (f := fun k => Nat.choose z k * Nat.choose (s - 1 + (i - k)) (i - k))
    (fun _ _ => Nat.zero_le _) hmem
  simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero] at h1
  have hpos : 0 < Nat.choose (s - 1 + i) i := Nat.choose_pos (by omega)
  omega

private noncomputable def invPoly (s h : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (h + 1), C (Nat.choose (s - 1 + j) j : ℤ) * X ^ j

private lemma coeff_invPoly (s h i : ℕ) :
    (invPoly s h).coeff i = if i ≤ h then (Nat.choose (s - 1 + i) i : ℤ) else 0 := by
  unfold invPoly
  rw [finsetSum_coeff]
  by_cases hi : i ≤ h
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp [coeff_X_pow]
    · intro j _ hne
      simp [coeff_X_pow, Ne.symm hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjl : j ≤ h := by simp only [Finset.mem_range] at hj; omega
    simp [coeff_X_pow, show i ≠ j by omega]

private lemma one_sub_X_mul_invPoly_succ {s h : ℕ} (hs : 1 ≤ s) :
    X ^ (h + 1) ∣ (1 - X : ℤ[X]) * invPoly (s + 1) h - invPoly s h := by
  rw [X_pow_dvd_iff]
  intro i hi
  have hile : i ≤ h := by omega
  cases i with
  | zero =>
    rw [coeff_sub, sub_mul, one_mul, coeff_sub, coeff_X_mul_zero, coeff_invPoly, coeff_invPoly,
      if_pos hile, if_pos hile]
    simp
  | succ j =>
    rw [coeff_sub, sub_mul, one_mul, coeff_sub, coeff_X_mul, coeff_invPoly, coeff_invPoly,
      coeff_invPoly, if_pos hile, if_pos (by omega : j ≤ h), if_pos hile]
    have h1 : s + 1 - 1 + (j + 1) = s + j + 1 := by omega
    have h2 : s + 1 - 1 + j = s + j := by omega
    have h3 : s - 1 + (j + 1) = s + j := by omega
    rw [h1, h2, h3]
    have hpascal : Nat.choose (s + j + 1) (j + 1) =
        Nat.choose (s + j) j + Nat.choose (s + j) (j + 1) :=
      Nat.choose_succ_succ (s + j) j
    have hzp : (Nat.choose (s + j + 1) (j + 1) : ℤ) =
        (Nat.choose (s + j) j : ℤ) + (Nat.choose (s + j) (j + 1) : ℤ) := by
      exact_mod_cast hpascal
    linarith

private lemma one_sub_X_pow_mul_invPoly {s h : ℕ} (hs : 1 ≤ s) :
    X ^ (h + 1) ∣ (1 - X : ℤ[X]) ^ s * invPoly s h - 1 := by
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have heq : (1 - X : ℤ[X]) ^ 1 * invPoly 1 h - 1 = -(X ^ (h + 1)) := by
        rw [pow_one]
        have hgeom : (invPoly 1 h) * (1 - X) = 1 - X ^ (h + 1) := by
          have : invPoly 1 h = ∑ j ∈ Finset.range (h + 1), X ^ j := by
            unfold invPoly; refine Finset.sum_congr rfl fun j _ => ?_; simp
          rw [this]
          have h1 := geom_sum_mul (X : ℤ[X]) (h + 1)
          linear_combination -h1
        linear_combination hgeom
      rw [heq]
      exact dvd_neg.mpr dvd_rfl
    · have hk1 : 1 ≤ k := by omega
      have hstep := one_sub_X_mul_invPoly_succ (h := h) hk1
      have hsplit : (1 - X : ℤ[X]) ^ (k + 1) * invPoly (k + 1) h - 1 =
          (1 - X : ℤ[X]) ^ k * ((1 - X : ℤ[X]) * invPoly (k + 1) h - invPoly k h) +
          ((1 - X : ℤ[X]) ^ k * invPoly k h - 1) := by ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_right hstep _) (ih hk1)

private noncomputable def Qpos (z s h : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (h + 1), C (qCoeff z s i : ℤ) * X ^ i

private noncomputable def Qalt (z h : ℕ) : ℤ[X] :=
  ∑ l ∈ Finset.range (h + 1),
    C ((Nat.choose z l : ℤ) * (2 : ℤ) ^ l) * X ^ l * (1 - X : ℤ[X]) ^ (h - l)

private lemma Qpos_natDegree_le (z s h : ℕ) : (Qpos z s h).natDegree ≤ h := by
  unfold Qpos
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hih : i ≤ h := by simp only [Finset.mem_range] at hi; omega
  exact (natDegree_C_mul_X_pow_le _ _).trans hih

private lemma Qalt_natDegree_le (z h : ℕ) : (Qalt z h).natDegree ≤ h := by
  unfold Qalt
  refine natDegree_sum_le_of_forall_le _ _ fun l hl => ?_
  have hlh : l ≤ h := by simp only [Finset.mem_range] at hl; omega
  calc (C ((Nat.choose z l : ℤ) * (2 : ℤ) ^ l) * X ^ l * (1 - X : ℤ[X]) ^ (h - l)).natDegree
      ≤ (C ((Nat.choose z l : ℤ) * (2 : ℤ) ^ l) * X ^ l).natDegree +
        ((1 - X : ℤ[X]) ^ (h - l)).natDegree := natDegree_mul_le
    _ ≤ l + (h - l) * (1 - X : ℤ[X]).natDegree :=
        Nat.add_le_add (natDegree_C_mul_X_pow_le _ _) (natDegree_pow_le)
    _ ≤ l + (h - l) * 1 := by
        apply Nat.add_le_add_left
        apply Nat.mul_le_mul_left
        exact (natDegree_sub_le 1 X).trans (by simp [natDegree_one, natDegree_X])
    _ = h := by omega

private lemma Qpos_congr {z s : ℕ} (hs : 1 ≤ s) (hsz : s < z) :
    X ^ (z - s + 1) ∣ (1 + X : ℤ[X]) ^ z - (1 - X : ℤ[X]) ^ s * Qpos z s (z - s) := by
  set h := z - s
  let Bz : ℤ[X] := ∑ k ∈ Finset.range (h + 1), C (Nat.choose z k : ℤ) * X ^ k
  have hBz : X ^ (h + 1) ∣ (1 + X : ℤ[X]) ^ z - Bz := by
    rw [X_pow_dvd_iff]
    intro i hi
    have hih : i ≤ h := by omega
    rw [coeff_sub]
    have h1 : ((1 + X : ℤ[X]) ^ z).coeff i = (Nat.choose z i : ℤ) := by
      rw [add_comm, add_pow]
      simp only [one_pow, mul_one, finsetSum_coeff]
      rw [Finset.sum_eq_single i]
      · rw [mul_comm (X ^ i), coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, coeff_natCast_ite, if_pos rfl]
      · intro j _ hne
        rw [mul_comm (X ^ j), show ((Nat.choose z j : ℤ[X])) = C (Nat.choose z j : ℤ) by simp,
          coeff_C_mul_X_pow, if_neg (Ne.symm hne)]
      · intro hnot
        have : z < i := by simp only [Finset.mem_range] at hnot; omega
        omega
    have h2 : Bz.coeff i = (Nat.choose z i : ℤ) := by
      dsimp [Bz]
      rw [finsetSum_coeff, Finset.sum_eq_single i]
      · simp [coeff_X_pow]
      · intro j _ hne; simp [coeff_X_pow, Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    linarith
  have hQ : X ^ (h + 1) ∣ Bz * invPoly s h - Qpos z s h := by
    rw [X_pow_dvd_iff]
    intro i hi
    have hih : i ≤ h := by omega
    rw [coeff_sub, coeff_mul]
    have hprod_eq : ∑ p ∈ Finset.antidiagonal i, Bz.coeff p.1 * (invPoly s h).coeff p.2 =
        (qCoeff z s i : ℤ) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Bz.coeff a * (invPoly s h).coeff b)]
      unfold qCoeff
      push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      have hki : k ≤ i := by simp only [Finset.mem_range] at hk; omega
      have h1 : Bz.coeff k = (Nat.choose z k : ℤ) := by
        dsimp [Bz]
        rw [finsetSum_coeff, Finset.sum_eq_single k]
        · simp [coeff_X_pow]
        · intro j _ hne; simp [coeff_X_pow, Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [h1, coeff_invPoly, if_pos (by omega)]
    have hq_eq : (Qpos z s h).coeff i = (qCoeff z s i : ℤ) := by
      unfold Qpos
      rw [finsetSum_coeff, Finset.sum_eq_single i]
      · simp [coeff_X_pow]
      · intro j _ hne; simp [coeff_X_pow, Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    linarith
  have hinv := one_sub_X_pow_mul_invPoly (s := s) (h := h) hs
  have hsplit : (1 + X : ℤ[X]) ^ z - (1 - X : ℤ[X]) ^ s * Qpos z s h =
      ((1 + X : ℤ[X]) ^ z - Bz) -
      Bz * ((1 - X : ℤ[X]) ^ s * invPoly s h - 1) +
      (1 - X : ℤ[X]) ^ s * (Bz * invPoly s h - Qpos z s h) := by ring
  rw [hsplit]
  exact dvd_add (dvd_sub hBz (dvd_mul_of_dvd_right hinv _)) (dvd_mul_of_dvd_right hQ _)

private lemma qCoeff_sum {z s : ℕ} (hs : 1 ≤ s) (hsz : s < z) :
    ∑ i ∈ Finset.range (z - s + 1), qCoeff z s i = 2 ^ (z - s) * Nat.choose z (z - s) := by
  set h := z - s
  have hQalt : X ^ (h + 1) ∣ (1 + X : ℤ[X]) ^ z - (1 - X : ℤ[X]) ^ s * Qalt z h := by
    have hbinom : (1 + X : ℤ[X]) ^ z =
        ∑ l ∈ Finset.range (z + 1),
          C ((Nat.choose z l : ℤ) * (2 : ℤ) ^ l) * X ^ l * (1 - X : ℤ[X]) ^ (z - l) := by
      have : (1 + X : ℤ[X]) = 2 * X + (1 - X) := by ring
      rw [this, add_pow]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_pow, show (2 : ℤ[X]) = C 2 by simp, ← map_pow,
        show (Nat.choose z l : ℤ[X]) = C (Nat.choose z l : ℤ) by simp, C_mul]
      ring
    have hsplit_sum : (1 - X : ℤ[X]) ^ s * Qalt z h =
        ∑ l ∈ Finset.range (h + 1),
          C ((Nat.choose z l : ℤ) * (2 : ℤ) ^ l) * X ^ l * (1 - X : ℤ[X]) ^ (z - l) := by
      unfold Qalt
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlh : l ≤ h := by simp only [Finset.mem_range] at hl; omega
      have hexp : s + (h - l) = z - l := by omega
      calc (1 - X : ℤ[X]) ^ s * (C ((Nat.choose z l : ℤ) * (2 : ℤ) ^ l) * X ^ l * (1 - X) ^ (h - l))
          = C ((Nat.choose z l : ℤ) * (2 : ℤ) ^ l) * X ^ l * ((1 - X) ^ s * (1 - X) ^ (h - l)) := by ring
        _ = C ((Nat.choose z l : ℤ) * (2 : ℤ) ^ l) * X ^ l * (1 - X) ^ (s + (h - l)) := by rw [← pow_add]
        _ = C ((Nat.choose z l : ℤ) * (2 : ℤ) ^ l) * X ^ l * (1 - X) ^ (z - l) := by rw [hexp]
    rw [hbinom, hsplit_sum]
    have hrem : (∑ l ∈ Finset.range (z + 1),
          C ((Nat.choose z l : ℤ) * (2 : ℤ) ^ l) * X ^ l * (1 - X : ℤ[X]) ^ (z - l)) -
        (∑ l ∈ Finset.range (h + 1),
          C ((Nat.choose z l : ℤ) * (2 : ℤ) ^ l) * X ^ l * (1 - X : ℤ[X]) ^ (z - l)) =
        ∑ l ∈ Finset.Ico (h + 1) (z + 1),
          C ((Nat.choose z l : ℤ) * (2 : ℤ) ^ l) * X ^ l * (1 - X : ℤ[X]) ^ (z - l) := by
      rw [← Finset.sum_range_add_sum_Ico _ (show h + 1 ≤ z + 1 by omega)]
      ring
    rw [hrem]
    refine Finset.dvd_sum fun l hl => ?_
    have hge : h + 1 ≤ l := (Finset.mem_Ico.mp hl).1
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow X hge) _) _
  have hQpos := Qpos_congr hs hsz
  have hdvd_diff : X ^ (h + 1) ∣ (1 - X : ℤ[X]) ^ s * (Qpos z s h - Qalt z h) := by
    have heq : (1 - X : ℤ[X]) ^ s * (Qpos z s h - Qalt z h) =
        ((1 + X : ℤ[X]) ^ z - (1 - X : ℤ[X]) ^ s * Qalt z h) -
        ((1 + X : ℤ[X]) ^ z - (1 - X : ℤ[X]) ^ s * Qpos z s h) := by ring
    rw [heq]
    exact dvd_sub hQalt hQpos
  have hdvd_plain : X ^ (h + 1) ∣ Qpos z s h - Qalt z h := by
    have hinv := one_sub_X_pow_mul_invPoly (s := s) (h := h) hs
    have heq : Qpos z s h - Qalt z h =
        invPoly s h * ((1 - X : ℤ[X]) ^ s * (Qpos z s h - Qalt z h)) -
        ((1 - X : ℤ[X]) ^ s * invPoly s h - 1) * (Qpos z s h - Qalt z h) := by ring
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_right hdvd_diff _) (dvd_mul_of_dvd_left hinv _)
  have hzero : Qpos z s h - Qalt z h = 0 := by
    ext i
    rw [coeff_zero]
    by_cases hi : i < h + 1
    · exact (X_pow_dvd_iff.mp hdvd_plain) i hi
    · have hih : h < i := by omega
      rw [coeff_sub]
      have h1 : (Qpos z s h).coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by linarith [Qpos_natDegree_le z s h])
      have h2 : (Qalt z h).coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by linarith [Qalt_natDegree_le z h])
      linarith
  have heq_poly : Qpos z s h = Qalt z h := sub_eq_zero.mp hzero
  have heval := congrArg (Polynomial.eval (1 : ℤ)) heq_poly
  have hL : (Qpos z s h).eval (1 : ℤ) = ∑ i ∈ Finset.range (h + 1), (qCoeff z s i : ℤ) := by
    unfold Qpos; simp [eval_finsetSum]
  have hR : (Qalt z h).eval (1 : ℤ) = (2 : ℤ) ^ h * (Nat.choose z h : ℤ) := by
    unfold Qalt
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one, sub_self,
      one_pow, mul_one]
    rw [Finset.sum_eq_single h]
    · simp; ring
    · intro l hl hne
      have hlh : l < h := by simp only [Finset.mem_range] at hl; omega
      rw [zero_pow (by omega : h - l ≠ 0), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hL, hR] at heval
  exact_mod_cast heval

/-- Homogenized polynomial evaluation `∑ k ≤ d, P.coeff k * A^k * B^(d - k)`. -/
private noncomputable def homEval (d : ℕ) (A B : ℤ) (P : ℤ[X]) : ℤ :=
  ∑ k ∈ Finset.range (d + 1), P.coeff k * A ^ k * B ^ (d - k)

private lemma homEval_sub (d : ℕ) (A B : ℤ) (P Q : ℤ[X]) :
    homEval d A B (P - Q) = homEval d A B P - homEval d A B Q := by
  unfold homEval
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_sub]; ring

private lemma homEval_add_pow (d : ℕ) (A B : ℤ) :
    homEval d A B ((1 + X : ℤ[X]) ^ d) = (B + A) ^ d := by
  unfold homEval
  conv_rhs => rw [add_comm B A, add_pow]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 : ((1 + X : ℤ[X]) ^ d).coeff k = (Nat.choose d k : ℤ) := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one, finsetSum_coeff]
    rw [Finset.sum_eq_single k]
    · rw [mul_comm (X ^ k), show ((Nat.choose d k : ℤ[X])) = C (Nat.choose d k : ℤ) by simp,
        coeff_C_mul_X_pow, if_pos rfl]
    · intro j _ hne
      rw [mul_comm (X ^ j), show ((Nat.choose d j : ℤ[X])) = C (Nat.choose d j : ℤ) by simp,
        coeff_C_mul_X_pow, if_neg (Ne.symm hne)]
    · intro hnot; exact absurd hk hnot
  rw [h1]; ring

private lemma homEval_mul {d1 d2 : ℕ} (A B : ℤ) {P Q : ℤ[X]}
    (hP : P.natDegree ≤ d1) (hQ : Q.natDegree ≤ d2) :
    homEval (d1 + d2) A B (P * Q) = homEval d1 A B P * homEval d2 A B Q := by
  unfold homEval
  have hL : ∑ k ∈ Finset.range (d1 + d2 + 1), (P * Q).coeff k * A ^ k * B ^ (d1 + d2 - k) =
      ∑ p ∈ Finset.range (d1 + 1) ×ˢ Finset.range (d2 + 1),
        P.coeff p.1 * Q.coeff p.2 * A ^ (p.1 + p.2) * B ^ (d1 + d2 - (p.1 + p.2)) := by
    let S := (Finset.range (d1 + d2 + 1)).sigma fun k => Finset.antidiagonal k
    let T := Finset.range (d1 + 1) ×ˢ Finset.range (d2 + 1)
    have hsum1 : ∑ k ∈ Finset.range (d1 + d2 + 1), (P * Q).coeff k * A ^ k * B ^ (d1 + d2 - k) =
        ∑ q ∈ S, P.coeff q.2.1 * Q.coeff q.2.2 * A ^ q.1 * B ^ (d1 + d2 - q.1) := by
      dsimp [S]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_mul, Finset.sum_mul, Finset.sum_mul]
    rw [hsum1]
    have hsub : ∑ p ∈ T, P.coeff p.1 * Q.coeff p.2 * A ^ (p.1 + p.2) * B ^ (d1 + d2 - (p.1 + p.2)) =
        ∑ q ∈ S, P.coeff q.2.1 * Q.coeff q.2.2 * A ^ q.1 * B ^ (d1 + d2 - q.1) := by
      rw [← Finset.sum_image (f := fun q : Σ _ : ℕ, ℕ × ℕ => P.coeff q.2.1 * Q.coeff q.2.2 * A ^ q.1 * B ^ (d1 + d2 - q.1))
        (g := fun p : ℕ × ℕ => (⟨p.1 + p.2, p⟩ : Σ _ : ℕ, ℕ × ℕ)) (fun _ _ _ _ h => by injection h)]
      refine Finset.sum_subset ?_ ?_
      · intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        simp only [T, Finset.mem_product, Finset.mem_range] at hp
        simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
        exact ⟨by omega, trivial⟩
      · intro q hq hnot
        simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hq
        have hout : ¬ (q.2.1 ≤ d1 ∧ q.2.2 ≤ d2) := by
          intro ⟨h1, h2⟩
          apply hnot
          refine Finset.mem_image.mpr ⟨q.2, ?_, ?_⟩
          · simp only [T, Finset.mem_product, Finset.mem_range]; omega
          · cases q; dsimp at hq ⊢; rw [hq.2]
        by_cases h1 : d1 < q.2.1
        · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP h1)]; simp
        · have h2 : d2 < q.2.2 := by omega
          rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ h2)]; simp
    exact hsub.symm
  rw [hL, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi' : i ≤ d1 := by simp only [Finset.mem_range] at hi; omega
  have hj' : j ≤ d2 := by simp only [Finset.mem_range] at hj; omega
  rw [show d1 + d2 - (i + j) = (d1 - i) + (d2 - j) by omega, pow_add, pow_add]
  ring

private lemma dvd_homEval_of_X_pow_dvd {d m : ℕ} (A B : ℤ) {P : ℤ[X]}
    (h : X ^ m ∣ P) : A ^ m ∣ homEval d A B P := by
  unfold homEval
  refine Finset.dvd_sum fun k _ => ?_
  by_cases hkm : k < m
  · rw [(X_pow_dvd_iff.mp h) k hkm]; simp
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow A (by omega)) _) _

/-- **Lemma 2.1(1) (§53.1)**: if `U^K + V^s = c^z` with `s < z` and `2*(z-s)+2 ≤ K`
    for a primitive Pythagorean triple, then `c < 2^(z-s+1) * Nat.choose z (z-s)`. -/
theorem primitive_sec53_bound_small_h {U V c K z s : ℕ}
    (hp : Elementary.PythPrim U V c) (hs1 : 1 ≤ s) (hsz : s < z)
    (hK : 2 * (z - s) + 2 ≤ K) (heq : U ^ K + V ^ s = c ^ z) :
    c < 2 ^ (z - s + 1) * Nat.choose z (z - s) := by
  obtain ⟨g, r, s0, hg, hs01, hs0r, hcop_rs, hadd, hsub, hU⟩ := pyth_param hp
  set h := z - s
  set A : ℕ := r ^ 2
  set B : ℕ := s0 ^ 2
  set mg : ℕ := 2 / g
  have hr_pos : 0 < r := by omega
  have hAB_pos : 0 < A ∧ 0 < B := ⟨by positivity, by positivity⟩
  have hBA : B < A := Nat.pow_lt_pow_left hs0r (by norm_num)
  have hA_ge4 : 4 ≤ A := by
    have : 2 ≤ r := by omega
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ r ^ 2 := Nat.pow_le_pow_left this 2
  have hmg_le2 : mg ≤ 2 := by rcases hg with rfl | rfl <;> decide
  have hmg_pos : 0 < mg := by rcases hg with rfl | rfl <;> decide
  have hcop_AB : A.Coprime B := (hcop_rs.pow_left 2).pow_right 2
  have hdvd_eq : (A : ℤ) ^ (h + 1) ∣ ((B : ℤ) + (A : ℤ)) ^ z - (mg : ℤ) ^ h * ((A : ℤ) - (B : ℤ)) ^ s := by
    have hAr : A ^ (h + 1) ∣ U ^ K := by
      rw [hU]
      calc A ^ (h + 1) = r ^ (2 * (h + 1)) := by rw [← pow_mul]
        _ ∣ r ^ K := pow_dvd_pow r (by omega)
        _ ∣ (g * r * s0) ^ K := by
          rw [mul_pow, mul_pow]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _
    have hsub_eq : (mg : ℤ) ^ z * (U : ℤ) ^ K =
        ((B : ℤ) + (A : ℤ)) ^ z - (mg : ℤ) ^ h * ((A : ℤ) - (B : ℤ)) ^ s := by
      have h2c : A + B = mg * c := by rcases hg with rfl | rfl <;> (dsimp [A, B, mg]; omega)
      have h2V : A - B = mg * V := by rcases hg with rfl | rfl <;> (dsimp [A, B, mg]; omega)
      have hnat : mg ^ z * U ^ K + mg ^ h * (A - B) ^ s = (A + B) ^ z := by
        rw [h2c, h2V, mul_pow, mul_pow, ← mul_assoc, ← pow_add, show h + s = z by omega,
          ← mul_add, heq]
      zify [hBA.le] at hnat
      rw [add_comm (B : ℤ) (A : ℤ)]
      linarith
    rw [← hsub_eq]
    exact dvd_mul_of_dvd_right (by exact_mod_cast hAr) _
  -- Homogenize the polynomial identity from `Qpos_congr`
  have hhom_dvd : (A : ℤ) ^ (h + 1) ∣
      ((B : ℤ) + (A : ℤ)) ^ z - ((B : ℤ) - (A : ℤ)) ^ s *
        ∑ i ∈ Finset.range (h + 1), (qCoeff z s i : ℤ) * (A : ℤ) ^ i * (B : ℤ) ^ (h - i) := by
    have hdiv := dvd_homEval_of_X_pow_dvd (d := z) (A : ℤ) (B : ℤ) (Qpos_congr hs1 hsz)
    rw [homEval_sub, homEval_add_pow] at hdiv
    have hQdeg : (Qpos z s h).natDegree ≤ h := Qpos_natDegree_le z s h
    have h1deg : ((1 - X : ℤ[X]) ^ s).natDegree ≤ s := by
      have h1X : (1 - X : ℤ[X]).natDegree ≤ 1 :=
        (natDegree_sub_le (1 : ℤ[X]) X).trans (by simp [natDegree_one, natDegree_X])
      exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left s h1X)
    have hmul_eq : homEval z (A : ℤ) (B : ℤ) ((1 - X : ℤ[X]) ^ s * Qpos z s h) =
        homEval s (A : ℤ) (B : ℤ) ((1 - X : ℤ[X]) ^ s) *
        homEval h (A : ℤ) (B : ℤ) (Qpos z s h) := by
      have hz_eq : s + h = z := by omega
      have hmul := homEval_mul (A : ℤ) (B : ℤ) h1deg hQdeg
      rwa [hz_eq] at hmul
    have hsub_ev : homEval s (A : ℤ) (B : ℤ) ((1 - X : ℤ[X]) ^ s) = ((B : ℤ) - (A : ℤ)) ^ s := by
      have h1X : (1 - X : ℤ[X]) = 1 + (-X) := by ring
      rw [h1X]
      unfold homEval
      conv_rhs => rw [show (B : ℤ) - (A : ℤ) = (-(A : ℤ)) + (B : ℤ) by ring, add_pow]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hc1 : ((1 + -X : ℤ[X]) ^ s).coeff k = (Nat.choose s k : ℤ) * (-1 : ℤ) ^ k := by
        rw [add_comm, add_pow]
        simp only [one_pow, mul_one, finsetSum_coeff]
        rw [Finset.sum_eq_single k]
        · rw [show ((-X : ℤ[X]) ^ k * (Nat.choose s k : ℤ[X])) =
            C ((Nat.choose s k : ℤ) * (-1 : ℤ) ^ k) * X ^ k by
              rw [neg_eq_neg_one_mul (X : ℤ[X]), mul_pow, C_mul, C_pow, C_neg, C_1]; simp; ring,
            coeff_C_mul_X_pow, if_pos rfl]
        · intro j _ hne
          rw [show ((-X : ℤ[X]) ^ j * (Nat.choose s j : ℤ[X])) =
            C ((Nat.choose s j : ℤ) * (-1 : ℤ) ^ j) * X ^ j by
              rw [neg_eq_neg_one_mul (X : ℤ[X]), mul_pow, C_mul, C_pow, C_neg, C_1]; simp; ring,
            coeff_C_mul_X_pow, if_neg (Ne.symm hne)]
        · intro hnot; exact absurd hk hnot
      rw [hc1, neg_eq_neg_one_mul, mul_pow]; ring
    have hQ_ev : homEval h (A : ℤ) (B : ℤ) (Qpos z s h) =
        ∑ i ∈ Finset.range (h + 1), (qCoeff z s i : ℤ) * (A : ℤ) ^ i * (B : ℤ) ^ (h - i) := by
      unfold homEval Qpos
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [finsetSum_coeff, Finset.sum_eq_single i]
      · simp [coeff_X_pow]
      · intro j _ hne; simp [coeff_X_pow, Ne.symm hne]
      · intro hnot; exact absurd hi hnot
    rwa [hmul_eq, hsub_ev, hQ_ev] at hdiv
  set Sq : ℤ := ∑ i ∈ Finset.range (h + 1), (qCoeff z s i : ℤ) * (A : ℤ) ^ i * (B : ℤ) ^ (h - i)
  have hdvd_prod : (A : ℤ) ^ (h + 1) ∣ ((A : ℤ) - (B : ℤ)) ^ s * ((-1 : ℤ) ^ s * Sq - (mg : ℤ) ^ h) := by
    have hdiff := dvd_sub hhom_dvd hdvd_eq
    have hsign : ((B : ℤ) - (A : ℤ)) ^ s = (-1 : ℤ) ^ s * ((A : ℤ) - (B : ℤ)) ^ s := by
      rw [show (B : ℤ) - (A : ℤ) = (-1 : ℤ) * ((A : ℤ) - (B : ℤ)) by ring, mul_pow]
    have halg : (((B : ℤ) + (A : ℤ)) ^ z - ((B : ℤ) - (A : ℤ)) ^ s * Sq) -
        (((B : ℤ) + (A : ℤ)) ^ z - (mg : ℤ) ^ h * ((A : ℤ) - (B : ℤ)) ^ s) =
        -(((A : ℤ) - (B : ℤ)) ^ s * ((-1 : ℤ) ^ s * Sq - (mg : ℤ) ^ h)) := by
      rw [hsign]; ring
    rw [halg] at hdiff
    exact dvd_neg.mp hdiff
  have hcop_int : IsCoprime ((A : ℤ) ^ (h + 1)) (((A : ℤ) - (B : ℤ)) ^ s) := by
    have h1 : IsCoprime (A : ℤ) ((A : ℤ) - (B : ℤ)) := by
      have hab : IsCoprime (A : ℤ) (B : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_AB
      obtain ⟨u, v, huv⟩ := hab
      exact ⟨u + v, -v, by linarith⟩
    exact (h1.pow_left).pow_right
  have hdvd_N : (A : ℤ) ^ (h + 1) ∣ (-1 : ℤ) ^ s * Sq - (mg : ℤ) ^ h :=
    hcop_int.dvd_of_dvd_mul_left hdvd_prod
  have hSq_ge : (A : ℤ) ^ h ≤ Sq := by
    have hmem : h ∈ Finset.range (h + 1) := Finset.mem_range.mpr (by omega)
    have h1 := Finset.single_le_sum
      (f := fun i => (qCoeff z s i : ℤ) * (A : ℤ) ^ i * (B : ℤ) ^ (h - i))
      (fun i _ => by positivity) hmem
    simp only [Nat.sub_self, pow_zero, mul_one] at h1
    have hq1 : (1 : ℤ) ≤ (qCoeff z s h : ℤ) := by exact_mod_cast qCoeff_pos (z := z) (s := s) (i := h)
    calc (A : ℤ) ^ h = 1 * (A : ℤ) ^ h := by ring
      _ ≤ (qCoeff z s h : ℤ) * (A : ℤ) ^ h := mul_le_mul_of_nonneg_right hq1 (by positivity)
      _ ≤ Sq := h1
  have hSq_le : Sq ≤ (2 : ℤ) ^ h * (Nat.choose z h : ℤ) * (A : ℤ) ^ h := by
    calc Sq ≤ ∑ i ∈ Finset.range (h + 1), (qCoeff z s i : ℤ) * (A : ℤ) ^ h := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hih : i ≤ h := by simp only [Finset.mem_range] at hi; omega
          have hBpow : (B : ℤ) ^ (h - i) ≤ (A : ℤ) ^ (h - i) := by exact_mod_cast Nat.pow_le_pow_left hBA.le _
          calc (qCoeff z s i : ℤ) * (A : ℤ) ^ i * (B : ℤ) ^ (h - i)
              ≤ (qCoeff z s i : ℤ) * (A : ℤ) ^ i * (A : ℤ) ^ (h - i) :=
                mul_le_mul_of_nonneg_left hBpow (by positivity)
            _ = (qCoeff z s i : ℤ) * ((A : ℤ) ^ i * (A : ℤ) ^ (h - i)) := by ring
            _ = (qCoeff z s i : ℤ) * (A : ℤ) ^ h := by
                rw [← pow_add, Nat.add_sub_cancel' hih]
      _ = (∑ i ∈ Finset.range (h + 1), (qCoeff z s i : ℤ)) * (A : ℤ) ^ h := by rw [← Finset.sum_mul]
      _ = (2 : ℤ) ^ h * (Nat.choose z h : ℤ) * (A : ℤ) ^ h := by
          have := qCoeff_sum hs1 hsz
          have : ∑ i ∈ Finset.range (h + 1), (qCoeff z s i : ℤ) = (2 : ℤ) ^ h * (Nat.choose z h : ℤ) := by
            exact_mod_cast this
          rw [this]
  have hmg_lt_A : (mg : ℤ) ^ h < (A : ℤ) ^ h := by
    have h1 : mg < A := by omega
    exact_mod_cast Nat.pow_lt_pow_left h1 (by omega : h ≠ 0)
  have hN_ne : (-1 : ℤ) ^ s * Sq - (mg : ℤ) ^ h ≠ 0 := by
    rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have : (-1 : ℤ) ^ (k + k) = 1 := by rw [show k + k = 2 * k by ring, pow_mul]; norm_num
      rw [this, one_mul]; omega
    · have : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [this]; linarith [show (0 : ℤ) < (A : ℤ) ^ h by positivity, show (0 : ℤ) < (mg : ℤ) ^ h by positivity]
  have hN_abs_lt : |(-1 : ℤ) ^ s * Sq - (mg : ℤ) ^ h| <
      (A : ℤ) ^ h * ((2 : ℤ) ^ h * (Nat.choose z h : ℤ) + 1) := by
    have hSq_nonneg : 0 ≤ Sq := le_trans (by positivity) hSq_ge
    have hmg_nonneg : 0 ≤ (mg : ℤ) ^ h := by positivity
    have hterm_nn : (0 : ℤ) ≤ (2 : ℤ) ^ h * (Nat.choose z h : ℤ) * (A : ℤ) ^ h := by positivity
    have hAh_pos : (0 : ℤ) < (A : ℤ) ^ h := by positivity
    have hexp : (A : ℤ) ^ h * ((2 : ℤ) ^ h * (Nat.choose z h : ℤ) + 1) =
        (2 : ℤ) ^ h * (Nat.choose z h : ℤ) * (A : ℤ) ^ h + (A : ℤ) ^ h := by ring
    rw [hexp, abs_lt]
    constructor
    · rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have : (-1 : ℤ) ^ (k + k) = 1 := by rw [show k + k = 2 * k by ring, pow_mul]; norm_num
        rw [this, one_mul]
        linarith only [hSq_nonneg, hmg_lt_A, hterm_nn, hAh_pos]
      · have : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [this]
        linarith only [hSq_le, hmg_nonneg, hmg_lt_A, hAh_pos]
    · rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have : (-1 : ℤ) ^ (k + k) = 1 := by rw [show k + k = 2 * k by ring, pow_mul]; norm_num
        rw [this, one_mul]
        linarith only [hSq_le, hmg_nonneg, hAh_pos]
      · have : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [this]
        linarith only [hSq_nonneg, hmg_nonneg, hterm_nn, hAh_pos]
  have hle_abs : (A : ℤ) ^ (h + 1) ≤ |(-1 : ℤ) ^ s * Sq - (mg : ℤ) ^ h| := by
    have hdvd_abs : (A : ℤ) ^ (h + 1) ∣ |(-1 : ℤ) ^ s * Sq - (mg : ℤ) ^ h| := by
      rcases abs_cases ((-1 : ℤ) ^ s * Sq - (mg : ℤ) ^ h) with ⟨h1, _⟩ | ⟨h1, _⟩
      · rwa [h1]
      · rw [h1]; exact dvd_neg.mpr hdvd_N
    exact Int.le_of_dvd (abs_pos.mpr hN_ne) hdvd_abs
  have hA_lt : (A : ℤ) < (2 : ℤ) ^ h * (Nat.choose z h : ℤ) + 1 := by
    have hcmp : (A : ℤ) ^ h * (A : ℤ) < (A : ℤ) ^ h * ((2 : ℤ) ^ h * (Nat.choose z h : ℤ) + 1) := by
      rw [← pow_succ]; exact lt_of_le_of_lt hle_abs hN_abs_lt
    exact lt_of_mul_lt_mul_left hcmp (by positivity)
  have hA_le : A ≤ 2 ^ h * Nat.choose z h := by
    have : A < 2 ^ h * Nat.choose z h + 1 := by exact_mod_cast hA_lt
    omega
  have hc_lt : c < 2 * A := by
    rcases hg with rfl | rfl <;> omega
  calc c < 2 * A := hc_lt
    _ ≤ 2 * (2 ^ h * Nat.choose z h) := Nat.mul_le_mul_left 2 hA_le
    _ = 2 ^ (h + 1) * Nat.choose z h := by rw [pow_succ']; ring

/-- **Lemma 2.1(2) (§53.1)**: if `U^K + V^s = c^z` with `3 ≤ z`, `z < K`, and `z < 2*s`,
    then `c^2 < 2^(3*z - 1)`. -/
theorem primitive_sec53_bound_large_s {U V c K z s : ℕ}
    (hp : Elementary.PythPrim U V c) (hz3 : 3 ≤ z) (hKz : z < K)
    (hs_gt : z < 2 * s) (heq : U ^ K + V ^ s = c ^ z) :
    c ^ 2 < 2 ^ (3 * z - 1) := by
  have ⟨hU3, hV3, hc5, _, hUc, hVc⟩ := Elementary.pyth_bounds hp
  by_cases hsz : s < z
  · have hK_ge : 2 * (z - s) + 2 ≤ K := by omega
    have hc_lt := primitive_sec53_bound_small_h hp (by omega) hsz hK_ge heq
    have hch : Nat.choose z (z - s) ≤ 2 ^ (z - 1) := by
      have hsum : ∑ i ∈ Finset.range (z + 1), Nat.choose z i = 2 ^ z := Nat.sum_range_choose z
      have h1 : Nat.choose z (z - s) + Nat.choose z s ≤ 2 ^ z := by
        have hne : z - s ≠ s := by omega
        have hm1 : z - s ∈ Finset.range (z + 1) := Finset.mem_range.mpr (by omega)
        have hm2 : s ∈ Finset.range (z + 1) := Finset.mem_range.mpr (by omega)
        have hsub : ({z - s, s} : Finset ℕ) ⊆ Finset.range (z + 1) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset (f := Nat.choose z) hsub
        rw [Finset.sum_pair hne, hsum] at hle
        exact hle
      have hsym : Nat.choose z (z - s) = Nat.choose z s := Nat.choose_symm hsz.le
      have : 2 ^ z = 2 * 2 ^ (z - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      omega
    have h1 : c < 2 ^ (z - s + 1) * 2 ^ (z - 1) :=
      lt_of_lt_of_le hc_lt (Nat.mul_le_mul_left _ hch)
    rw [← pow_add] at h1
    have h2 : c ^ 2 < (2 ^ (z - s + 1 + (z - 1))) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
    rw [← pow_mul] at h2
    have hexp : (z - s + 1 + (z - 1)) * 2 ≤ 3 * z - 1 := by omega
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) hexp)
  · by_cases hgt : z < s
    · -- max(U, V)^2 ≥ c^2 / 2, and max(U, V)^(z+1) < c^z
      have hmax_sq : c ^ 2 ≤ 2 * (max U V) ^ 2 := by
        have hpyth := hp.2.2.2.2
        have h1 : U ^ 2 ≤ (max U V) ^ 2 := Nat.pow_le_pow_left (le_max_left U V) 2
        have h2 : V ^ 2 ≤ (max U V) ^ 2 := Nat.pow_le_pow_left (le_max_right U V) 2
        omega
      have hmax_lt : (max U V) ^ (z + 1) < c ^ z := by
        rcases le_total U V with hle | hle
        · rw [max_eq_right hle]
          calc V ^ (z + 1) ≤ V ^ s := Nat.pow_le_pow_right (by omega) (by omega)
            _ < c ^ z := by have : 0 < U ^ K := pow_pos hp.1 K; omega
        · rw [max_eq_left hle]
          calc U ^ (z + 1) ≤ U ^ K := Nat.pow_le_pow_right (by omega) (by omega)
            _ < c ^ z := by have : 0 < V ^ s := pow_pos hp.2.1 s; omega
      have hsq : c ^ (2 * (z + 1)) < 2 ^ (z + 1) * c ^ (2 * z) := by
        calc c ^ (2 * (z + 1)) = (c ^ 2) ^ (z + 1) := by rw [pow_mul]
          _ ≤ (2 * (max U V) ^ 2) ^ (z + 1) := Nat.pow_le_pow_left hmax_sq _
          _ = 2 ^ (z + 1) * ((max U V) ^ (z + 1)) ^ 2 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (z + 1)]
          _ < 2 ^ (z + 1) * (c ^ z) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hmax_lt (by norm_num)) (by positivity)
          _ = 2 ^ (z + 1) * c ^ (2 * z) := by rw [← pow_mul, mul_comm z 2]
      rw [show 2 * (z + 1) = 2 + 2 * z by ring, pow_add] at hsq
      have hc2 : c ^ 2 < 2 ^ (z + 1) := lt_of_mul_lt_mul_right hsq (Nat.zero_le _)
      exact lt_of_lt_of_le hc2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    · -- s = z: A^2 ∣ (A + B)^z - (A - B)^z
      have hs_eq : s = z := by omega
      subst s
      obtain ⟨g, r, s0, hg, hs01, hs0r, hcop_rs, hadd, hsub, hU⟩ := pyth_param hp
      set A : ℕ := r ^ 2
      set B : ℕ := s0 ^ 2
      have hcop_AB : A.Coprime B := (hcop_rs.pow_left 2).pow_right 2
      have hA_ge4 : 4 ≤ A := by
        have : 2 ≤ r := by omega
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ r ^ 2 := Nat.pow_le_pow_left this 2
      have hmain : (A : ℤ) ^ 2 ∣ ((A : ℤ) + (B : ℤ)) ^ z - ((A : ℤ) - (B : ℤ)) ^ z := by
        set mg : ℕ := 2 / g
        have h2c : A + B = mg * c := by rcases hg with rfl | rfl <;> (dsimp [A, B, mg]; omega)
        have h2V : A - B = mg * V := by rcases hg with rfl | rfl <;> (dsimp [A, B, mg]; omega)
        have hnat : mg ^ z * U ^ K + (A - B) ^ z = (A + B) ^ z := by
          rw [h2c, h2V, mul_pow, mul_pow, ← mul_add, heq]
        have heq_z : ((A : ℤ) + (B : ℤ)) ^ z - ((A : ℤ) - (B : ℤ)) ^ z = (mg : ℤ) ^ z * (U : ℤ) ^ K := by
          have hBA : B ≤ A := (Nat.pow_lt_pow_left hs0r (by norm_num)).le
          zify [hBA] at hnat; linarith
        rw [heq_z]
        have hAr : A ^ 2 ∣ U ^ K := by
          rw [hU]
          calc A ^ 2 = r ^ 4 := by rw [← pow_mul]
            _ ∣ r ^ K := pow_dvd_pow r (by omega)
            _ ∣ (g * r * s0) ^ K := by
              rw [mul_pow, mul_pow]
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _
        exact dvd_mul_of_dvd_right (by exact_mod_cast hAr) _
      rcases Nat.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · -- z even: mod A^2 gives 2*z*A*B^(z-1) ≡ 0, so A ∣ 2*z
        have hmod : (A : ℤ) ^ 2 ∣ (2 : ℤ) * ((k + k : ℕ) : ℤ) * (A : ℤ) * (B : ℤ) ^ (k + k - 1) := by
          have h1 : ∀ (t : ℤ), (A : ℤ) ^ 2 ∣ ((B : ℤ) + t * (A : ℤ)) ^ (k + k) -
              ((B : ℤ) ^ (k + k) + ((k + k : ℕ) : ℤ) * t * (A : ℤ) * (B : ℤ) ^ (k + k - 1)) := by
            intro t
            rw [add_comm (B : ℤ), add_pow]
            have hsum_eq : (∑ m ∈ Finset.range (k + k + 1), (t * (A : ℤ)) ^ m * (B : ℤ) ^ (k + k - m) * (Nat.choose (k + k) m : ℤ)) -
                ((B : ℤ) ^ (k + k) + ((k + k : ℕ) : ℤ) * t * (A : ℤ) * (B : ℤ) ^ (k + k - 1)) =
                ∑ m ∈ Finset.Ico 2 (k + k + 1), (t * (A : ℤ)) ^ m * (B : ℤ) ^ (k + k - m) * (Nat.choose (k + k) m : ℤ) := by
              rw [← Finset.sum_range_add_sum_Ico _ (show 2 ≤ k + k + 1 by omega)]
              simp [Finset.sum_range_succ, Nat.choose_one_right]; ring
            rw [hsum_eq]
            refine Finset.dvd_sum fun m hm => ?_
            have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
            rw [mul_pow]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ hm2) _) _) _
          have hp1 := h1 1
          have hm1 := h1 (-1)
          have hsub_ev : ((B : ℤ) + (-1) * (A : ℤ)) ^ (k + k) = ((A : ℤ) - (B : ℤ)) ^ (k + k) := by
            rw [show (B : ℤ) + (-1) * (A : ℤ) = -((A : ℤ) - (B : ℤ)) by ring,
              show k + k = 2 * k by ring, pow_mul, pow_mul]; congr 1; ring
          rw [hsub_ev] at hm1
          have hadd_ev : ((B : ℤ) + 1 * (A : ℤ)) ^ (k + k) = ((A : ℤ) + (B : ℤ)) ^ (k + k) := by ring
          rw [hadd_ev] at hp1
          have hcomb := dvd_sub (dvd_sub hmain hp1) (dvd_neg.mpr hm1)
          convert hcomb using 1; ring
        have hA_dvd : (A : ℤ) ∣ (2 : ℤ) * ((k + k : ℕ) : ℤ) * (B : ℤ) ^ (k + k - 1) := by
          have : (A : ℤ) * (A : ℤ) ∣ (A : ℤ) * ((2 : ℤ) * ((k + k : ℕ) : ℤ) * (B : ℤ) ^ (k + k - 1)) := by
            have heq1 : (A : ℤ) ^ 2 = (A : ℤ) * (A : ℤ) := sq _
            have heq2 : (2 : ℤ) * ((k + k : ℕ) : ℤ) * (A : ℤ) * (B : ℤ) ^ (k + k - 1) =
                (A : ℤ) * ((2 : ℤ) * ((k + k : ℕ) : ℤ) * (B : ℤ) ^ (k + k - 1)) := by ring
            rwa [← heq1, ← heq2]
          exact (mul_dvd_mul_iff_left (by positivity : (A : ℤ) ≠ 0)).mp this
        have hA_dvd_n : A ∣ 2 * (k + k) * B ^ (k + k - 1) := by exact_mod_cast hA_dvd
        have hA_2z : A ∣ 2 * (k + k) := (hcop_AB.pow_right _).dvd_of_dvd_mul_right hA_dvd_n
        have hA_le : A ≤ 2 * (k + k) := Nat.le_of_dvd (by omega) hA_2z
        have hc_lt : c < 4 * (k + k) := by
          rcases hg with rfl | rfl <;> (have := (Nat.pow_lt_pow_left hs0r (by norm_num : 2 ≠ 0)); omega)
        have hpow_bd : ∀ m : ℕ, 3 ≤ m → 16 * m ^ 2 < 2 ^ (3 * m - 1) := by
          intro m hm
          induction m with
          | zero => omega
          | succ r ih =>
            by_cases hr3 : r < 3
            · have : r = 2 := by omega
              subst this; norm_num
            · have ihr := ih (by omega)
              have hstep : 16 * (r + 1) ^ 2 ≤ 8 * (16 * r ^ 2) := by nlinarith only [hr3]
              calc 16 * (r + 1) ^ 2 ≤ 8 * (16 * r ^ 2) := hstep
                _ < 8 * 2 ^ (3 * r - 1) := Nat.mul_lt_mul_of_pos_left ihr (by norm_num)
                _ = 2 ^ (3 * (r + 1) - 1) := by
                  rw [show 3 * (r + 1) - 1 = 3 + (3 * r - 1) by omega, pow_add]; norm_num
        calc c ^ 2 < (4 * (k + k)) ^ 2 := Nat.pow_lt_pow_left hc_lt (by norm_num)
          _ = 16 * (k + k) ^ 2 := by ring
          _ < 2 ^ (3 * (k + k) - 1) := hpow_bd (k + k) hz3
      · -- z odd: mod A gives 2*B^z ≡ 0, so A ∣ 2, contradicting A ≥ 4
        have hA_dvd : (A : ℤ) ∣ 2 * (B : ℤ) ^ (2 * k + 1) := by
          have h1 : (A : ℤ) ∣ ((A : ℤ) + (B : ℤ)) ^ (2 * k + 1) - ((A : ℤ) - (B : ℤ)) ^ (2 * k + 1) :=
            (dvd_pow_self (A : ℤ) (by norm_num : 2 ≠ 0)).trans hmain
          have h2 : ((A : ℤ) + (B : ℤ)) ^ (2 * k + 1) ≡ (B : ℤ) ^ (2 * k + 1) [ZMOD (A : ℤ)] := by
            have : (A : ℤ) + (B : ℤ) ≡ (B : ℤ) [ZMOD (A : ℤ)] := by
              rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
            exact this.pow _
          have h3 : ((A : ℤ) - (B : ℤ)) ^ (2 * k + 1) ≡ -(B : ℤ) ^ (2 * k + 1) [ZMOD (A : ℤ)] := by
            have : (A : ℤ) - (B : ℤ) ≡ -(B : ℤ) [ZMOD (A : ℤ)] := by
              rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
            have hp' := this.pow (2 * k + 1)
            rwa [show (-(B : ℤ)) ^ (2 * k + 1) = -(B : ℤ) ^ (2 * k + 1) by
              rw [pow_succ, pow_mul]; norm_num; ring] at hp'
          have h4 := h2.sub h3
          rw [show (B : ℤ) ^ (2 * k + 1) - -(B : ℤ) ^ (2 * k + 1) = 2 * (B : ℤ) ^ (2 * k + 1) by ring] at h4
          have hs := Int.modEq_iff_dvd.mp h4
          have hcomb := dvd_add h1 hs
          convert hcomb using 1; ring
        have hA_dvd_2 : A ∣ 2 :=
          (hcop_AB.pow_right _).dvd_of_dvd_mul_right (by exact_mod_cast hA_dvd)
        have : A ≤ 2 := Nat.le_of_dvd (by norm_num) hA_dvd_2
        omega

/-- For `3 ≤ z ≤ 8`, both cases of Lemma 2.1 yield `c ≤ 7168`. -/
theorem primitive_sec53_c_le_7168 {U V c K z s : ℕ}
    (hp : Elementary.PythPrim U V c) (hz3 : 3 ≤ z) (hz8 : z ≤ 8) (hKz : z < K) (hs1 : 1 ≤ s)
    (hcond : z < 2 * s ∨ (s < z ∧ 2 * (z - s) + 2 ≤ K))
    (heq : U ^ K + V ^ s = c ^ z) : c ≤ 7168 := by
  rcases hcond with hls | ⟨hsz, hK⟩
  · have hsq := primitive_sec53_bound_large_s hp hz3 hKz hls heq
    have h2 : 2 ^ (3 * z - 1) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : c ^ 2 < 7169 ^ 2 := by nlinarith only [hsq, h2]
    nlinarith only [this]
  · have hlt := primitive_sec53_bound_small_h hp hs1 hsz hK heq
    have htab : ∀ z' : ℕ, 3 ≤ z' → z' ≤ 8 → ∀ s' : ℕ, 1 ≤ s' → s' < z' →
        2 ^ (z' - s' + 1) * Nat.choose z' (z' - s') ≤ 7168 := by
      decide
    exact le_trans hlt.le (htab z hz3 hz8 s hs1 hsz)

/-! ## 4. Lemma 2.3: Primitive `K = 2z - 1, s = 1` -/

/-- **Lemma 2.3**: if `U^(2z-1) + V = c^z` (`z ≥ 3`) for a primitive Pythagorean triple,
    then its parameter `r` satisfies `r^(2z-3) < (2z)^(2z-1)`. -/
theorem primitive_K_eq_2z_sub_1_bound {U V c z : ℕ}
    (hp : Elementary.PythPrim U V c) (hz3 : 3 ≤ z)
    (heq : U ^ (2 * z - 1) + V = c ^ z) :
    ∃ g r s0 : ℕ,
      (g = 1 ∨ g = 2) ∧ 1 ≤ s0 ∧ s0 < r ∧ r.Coprime s0 ∧
      c + V = g * r ^ 2 ∧ c - V = g * s0 ^ 2 ∧ U = g * r * s0 ∧
      r ^ (2 * z - 3) < (2 * z) ^ (2 * z - 1) := by
  obtain ⟨g, r, s0, hg, hs01, hs0r, hcop_rs, hadd, hsub, hU⟩ := pyth_param hp
  refine ⟨g, r, s0, hg, hs01, hs0r, hcop_rs, hadd, hsub, hU, ?_⟩
  set A : ℕ := r ^ 2
  set B : ℕ := s0 ^ 2
  set mg : ℕ := 2 / g
  have hVc : V < c := (Elementary.pyth_bounds hp).2.2.2.2.2
  have hB_pos : 0 < B := pow_pos (by omega) 2
  have h2c : A + B = mg * c := by rcases hg with rfl | rfl <;> (dsimp [A, B, mg]; omega)
  have h2V : A - B = mg * V := by rcases hg with rfl | rfl <;> (dsimp [A, B, mg]; omega)
  have hBA : B < A := Nat.pow_lt_pow_left hs0r (by norm_num)
  have hA_ge4 : 4 ≤ A := by
    have : 2 ≤ r := by omega
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ r ^ 2 := Nat.pow_le_pow_left this 2
  have hmg_le2 : mg ≤ 2 := by rcases hg with rfl | rfl <;> decide
  have hmg_pos : 0 < mg := by rcases hg with rfl | rfl <;> decide
  have hB_pow : B ^ (2 * z - 1) < A := by
    have h1 : U ^ (2 * z - 1) < c ^ z := by have := hp.2.1; omega
    have hc_le : c < g * A := by
      rcases hg with rfl | rfl <;> omega
    have h3 : (g * r * s0) ^ (2 * z - 1) < (g * A) ^ z :=
      lt_of_lt_of_le (hU ▸ h1) (Nat.pow_le_pow_left hc_le.le z)
    rw [mul_pow, mul_pow, mul_pow] at h3
    have hAz : A ^ z = r ^ (2 * z) := by rw [← pow_mul]
    rw [hAz, show r ^ (2 * z) = r ^ (2 * z - 1) * r by rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at h3
    have hgz : g ^ z ≤ g ^ (2 * z - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : g ^ z * s0 ^ (2 * z - 1) * r ^ (2 * z - 1) < g ^ z * r * r ^ (2 * z - 1) := by
      calc g ^ z * s0 ^ (2 * z - 1) * r ^ (2 * z - 1)
          ≤ g ^ (2 * z - 1) * s0 ^ (2 * z - 1) * r ^ (2 * z - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hgz)
        _ = g ^ (2 * z - 1) * r ^ (2 * z - 1) * s0 ^ (2 * z - 1) := by ring
        _ < g ^ z * (r ^ (2 * z - 1) * r) := h3
        _ = g ^ z * r * r ^ (2 * z - 1) := by ring
    have hsr : s0 ^ (2 * z - 1) < r :=
      lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_right h4 (Nat.zero_le _)) (Nat.zero_le _)
    have hsq := Nat.pow_lt_pow_left hsr (by norm_num : 2 ≠ 0)
    rwa [← pow_mul, mul_comm (2 * z - 1) 2, pow_mul] at hsq
  by_cases hsmall : 2 * z * B < A
  · -- Main branch: r^(2z-1) ∣ N := (A+B)^z - A^z - mg^(z-1)*(A-B), 0 < N < 2*z*A^(z-1)*B
    have hlin := pow_add_lt_linear (by positivity : 0 < B) (by omega : 1 ≤ z) hsmall
    have hmg_V_lt : mg ^ (z - 1) * (A - B) < z * A ^ (z - 1) * B := by
      have h1 : mg ^ (z - 1) * (A - B) < 2 ^ (z - 1) * A := by
        calc mg ^ (z - 1) * (A - B) ≤ 2 ^ (z - 1) * (A - B) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmg_le2 _)
          _ < 2 ^ (z - 1) * A := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      have h2 : 2 ^ (z - 1) ≤ z * A ^ (z - 2) := by
        have : 2 ^ (z - 1) = 2 * 2 ^ (z - 2) := by rw [← pow_succ', show z - 2 + 1 = z - 1 by omega]
        rw [this]
        calc 2 * 2 ^ (z - 2) ≤ z * 2 ^ (z - 2) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ z * A ^ (z - 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      calc mg ^ (z - 1) * (A - B) < 2 ^ (z - 1) * A := h1
        _ ≤ z * A ^ (z - 2) * A := Nat.mul_le_mul_right A h2
        _ = z * A ^ (z - 1) := by rw [mul_assoc, ← pow_succ, show z - 2 + 1 = z - 1 by omega]
        _ ≤ z * A ^ (z - 1) * B := Nat.le_mul_of_pos_right _ hB_pos
    have hadd_gt : A ^ z + z * A ^ (z - 1) * B ≤ (A + B) ^ z := by
      rw [add_comm A B, add_pow]
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (z + 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_range]; rcases hx with rfl | rfl <;> omega
      have hle := Finset.sum_le_sum_of_subset
        (f := fun m => B ^ m * A ^ (z - m) * Nat.choose z m) hsub
      rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)] at hle
      simpa [Nat.choose_one_right, Nat.cast_id, mul_comm, mul_left_comm, mul_assoc] using hle
    set N := (A + B) ^ z - A ^ z - mg ^ (z - 1) * (A - B)
    have hN_pos : 0 < N := by dsimp [N]; omega
    have hN_lt : N < 2 * z * A ^ (z - 1) * B := by dsimp [N]; omega
    have hr_dvd_N : r ^ (2 * z - 1) ∣ N := by
      have hnat : mg ^ z * U ^ (2 * z - 1) + mg ^ (z - 1) * (A - B) = (A + B) ^ z := by
        rw [h2c, h2V, mul_pow, ← mul_assoc, ← pow_succ, show z - 1 + 1 = z by omega,
          ← mul_add, heq]
      have hr_Az : r ^ (2 * z - 1) ∣ A ^ z := by
        calc r ^ (2 * z - 1) ∣ r ^ (2 * z) := pow_dvd_pow r (by omega)
          _ = A ^ z := by rw [← pow_mul]
      have hr_U : r ^ (2 * z - 1) ∣ mg ^ z * U ^ (2 * z - 1) := by
        rw [hU, mul_pow, mul_pow]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _) _
      have hN_eq : N + A ^ z = mg ^ z * U ^ (2 * z - 1) := by
        dsimp [N]; omega
      have : N = mg ^ z * U ^ (2 * z - 1) - A ^ z := by omega
      rw [this]
      exact Nat.dvd_sub hr_U hr_Az
    have hle_N : r ^ (2 * z - 1) ≤ N := Nat.le_of_dvd hN_pos hr_dvd_N
    have hcmp : r ^ (2 * z - 1) < 2 * z * r ^ (2 * z - 2) * B := by
      have hAz : A ^ (z - 1) = r ^ (2 * z - 2) := by
        rw [← pow_mul]; congr 1; omega
      exact lt_of_le_of_lt hle_N (by rwa [hAz] at hN_lt)
    have hr_lt : r < 2 * z * B := by
      rw [show r ^ (2 * z - 1) = r ^ (2 * z - 2) * r by rw [← pow_succ, show 2 * z - 2 + 1 = 2 * z - 1 by omega]] at hcmp
      rw [show 2 * z * r ^ (2 * z - 2) * B = r ^ (2 * z - 2) * (2 * z * B) by ring] at hcmp
      exact lt_of_mul_lt_mul_left hcmp (Nat.zero_le _)
    have hpow := Nat.pow_lt_pow_left hr_lt (by omega : 2 * z - 1 ≠ 0)
    rw [mul_pow] at hpow
    have hfin : r ^ (2 * z - 1) < (2 * z) ^ (2 * z - 1) * r ^ 2 :=
      lt_of_lt_of_le hpow (Nat.mul_le_mul_left _ hB_pow.le)
    rw [show r ^ (2 * z - 1) = r ^ (2 * z - 3) * r ^ 2 by rw [← pow_add]; congr 1; omega] at hfin
    exact lt_of_mul_lt_mul_right hfin (Nat.zero_le _)
  · -- Direct branch: A ≤ 2*z*B ⇒ r^2 ≤ 2*z*B ⇒ r^(4z-2) ≤ (2z)^(2z-1)*r^2
    push Not at hsmall
    have hpow := Nat.pow_le_pow_left hsmall (2 * z - 1)
    rw [mul_pow] at hpow
    have hA_pow : A ^ (2 * z - 1) = r ^ (4 * z - 2) := by
      rw [← pow_mul]; congr 1; omega
    have hfin : r ^ (4 * z - 2) < (2 * z) ^ (2 * z - 1) * r ^ 2 :=
      lt_of_le_of_lt (hA_pow ▸ hpow) (Nat.mul_lt_mul_of_pos_left hB_pow (by positivity))
    have hle : r ^ (2 * z - 3) * r ^ 2 ≤ r ^ (4 * z - 2) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hle hfin) (Nat.zero_le _)

/-- Pure boolean checker for Lemma 2.3 finite range `3 ≤ z ≤ 8, r ≤ 24`. -/
private def checkPrim2zSub1 : Bool :=
  (List.range 6).all fun zi =>
    let z := zi + 3
    let K := 2 * z - 1
    (List.range 23).all fun ri =>
      let r := ri + 2
      (List.range (r - 1)).all fun si =>
        let s0 := si + 1
        if Nat.gcd r s0 != 1 then true
        else
          let ok1 :=
            if (r + s0) % 2 == 0 then
              let c := (r * r + s0 * s0) / 2
              let V := (r * r - s0 * s0) / 2
              let U := r * s0
              U ^ K + V != c ^ z
            else true
          let ok2 :=
            let c := r * r + s0 * s0
            let V := r * r - s0 * s0
            let U := 2 * r * s0
            U ^ K + V != c ^ z
          ok1 && ok2

private theorem checkPrim2zSub1_true : checkPrim2zSub1 = true := by
  decide

/-- Complete unconditional elimination of primitive `K = 2z - 1, s = 1` for `3 ≤ z ≤ 8`. -/
theorem primitive_K_eq_2z_sub_1_elim_3_to_8 {U V c z : ℕ}
    (hp : Elementary.PythPrim U V c) (hz3 : 3 ≤ z) (hz8 : z ≤ 8)
    (heq : U ^ (2 * z - 1) + V = c ^ z) : False := by
  obtain ⟨g, r, s0, hg, hs01, hs0r, hcop_rs, hadd, hsub, hU, hrbd⟩ :=
    primitive_K_eq_2z_sub_1_bound hp hz3 heq
  have hr_le : r ≤ 24 := by
    by_contra hgt; push Not at hgt
    have h25 : 25 ^ (2 * z - 3) ≤ r ^ (2 * z - 3) := Nat.pow_le_pow_left hgt _
    have hbad : (2 * z) ^ (2 * z - 1) ≤ 25 ^ (2 * z - 3) := by
      interval_cases z <;> norm_num
    omega
  have hcheck := checkPrim2zSub1_true
  unfold checkPrim2zSub1 at hcheck
  simp only [List.all_eq_true, List.mem_range] at hcheck
  have hrow := hcheck (z - 3) (by omega) (r - 2) (by omega) (s0 - 1) (by omega)
  simp only [show z - 3 + 3 = z by omega, show r - 2 + 2 = r by omega,
    show s0 - 1 + 1 = s0 by omega, hcop_rs.gcd_eq_one, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrow
  have hVc : V < c := (Elementary.pyth_bounds hp).2.2.2.2.2
  rcases hg with rfl | rfl
  · have hpar : (r + s0) % 2 = 0 := by
      have hsq : (r ^ 2 + s0 ^ 2) % 2 = 0 := by
        have : r ^ 2 + s0 ^ 2 = 2 * c := by omega
        omega
      have hr2 : r ^ 2 % 2 = r % 2 := by rw [sq, Nat.mul_mod]; have := Nat.mod_lt r (by omega : 0 < 2); interval_cases r % 2 <;> norm_num
      have hs2 : s0 ^ 2 % 2 = s0 % 2 := by rw [sq, Nat.mul_mod]; have := Nat.mod_lt s0 (by omega : 0 < 2); interval_cases s0 % 2 <;> norm_num
      omega
    have h1 := hrow.1
    simp only [hpar, beq_self_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at h1
    have hc_eq : (r * r + s0 * s0) / 2 = c := by rw [← sq, ← sq]; omega
    have hV_eq : (r * r - s0 * s0) / 2 = V := by rw [← sq, ← sq]; omega
    have hU_eq : r * s0 = U := by linarith only [hU]
    simp only [hc_eq, hV_eq, hU_eq] at h1
    exact h1 heq
  · have h2 := hrow.2
    simp only [bne_iff_ne, ne_eq] at h2
    have hc_eq : r * r + s0 * s0 = c := by rw [← sq, ← sq]; omega
    have hV_eq : r * r - s0 * s0 = V := by rw [← sq, ← sq]; omega
    have hU_eq : 2 * r * s0 = U := by linarith only [hU]
    simp only [hc_eq, hV_eq, hU_eq] at h2
    exact h2 heq

/-! ## 5. Exact 13 intermediate `n = 1` signatures for Package 2 char-0 Bézout certs -/

/-- All 13 intermediate primitive signatures `(K, z, s)` with `3 ≤ z ≤ 7`, `z + 1 < K < 2z - 1`
    that are not yet closed by Lemma 2.1, Lemma 2.2, Lemma 2.3, or `Global.hex`. -/
def small13 : List (ℕ × ℕ × ℕ) :=
  [(6, 4, 1), (7, 5, 1), (8, 5, 1), (7, 5, 2), (8, 6, 1), (9, 6, 1), (10, 6, 1),
   (8, 6, 2), (9, 6, 2), (9, 7, 1), (10, 7, 1), (11, 7, 1), (12, 7, 1)]

end Jesmanowicz.PrimitiveElementary
