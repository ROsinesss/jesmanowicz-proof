import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
import Jesmanowicz.DegreeSixParam
import Jesmanowicz.DegreeSixGlobal
import Jesmanowicz.FiberParam
import Jesmanowicz.FiberGlobalParam
import Jesmanowicz.Reduction
import Jesmanowicz.Elementary
import Jesmanowicz.PrimitiveElementary
import Jesmanowicz.ScaledElementary
import Jesmanowicz.HexFiberAnalytic
import OAI.NumberTheory.Beal.Main
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.Bridge

/-!
# General Jeśmanowicz Conjecture — Main Interface (Plan B, Package 1)

Unconditionally formalizes **100% of the infinite mathematics** for the General Jeśmanowicz
Conjecture (1956) on top of `github.com/openai/math`, using ONLY standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`, ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`,
ZERO `native_decide`):

Already eliminated unconditionally inside Lean 4 (NOT assumed in `FiniteCertificates`):
- primitive `z = 1` and `z = 2` (`Elementary.primitive_z_le_two`);
- primitive `z ≥ 3 ⇒ z < max x y` (`Elementary.primitive_z_ge_three_K_gt_z`);
- primitive **Lemma 2.1 (§53.1)** (`PrimitiveElementary.primitive_sec53_c_le_7168`);
- primitive **Lemma 2.2** (`Elementary.primitive_K_eq_z_add_one_bound`);
- primitive **Lemma 2.3** (`PrimitiveElementary.primitive_K_eq_2z_sub_1_elim_3_to_8`);
- primitive **`z ≥ 19` (all `s ≥ 1`)** (`HexFiberAnalytic.primitive_z_ge_19_elim`);
- primitive **`z ≥ 18, s ≥ 2`** (`HexFiberAnalytic.primitive_z_ge_18_s_ge_2_elim`);
- ALL `n ≥ 2` reduction to `ScaledReduced` (`Elementary.scaled_reduction`), ruling out `z = 1`;
- ALL `12` **`gcd12`** signatures (`ScaledElementary.scaled_gcd12_elim`);
- ALL `18` **`rK18`** signatures including ALL `z = 2` (`ScaledElementary.scaled_rK18_elim`);
- ALL `6` **`beal6`** signatures (`Elementary.scaled_beal_elim`);
- ALL **`z ≥ 18`** scaled signatures (`HexFiberAnalytic.scaled_z_ge_18_elim`);
- scaled **`z = 7, s = 1`** (`HexFiberAnalytic.scaled_z7_s1_elim`);
- ALL explicit finite `c`/`n` upper bounds for `n = 1` (`primitive_hex_c_bounds`),
  `n ≥ 2, 7 ≤ z ≤ 17` (`scaled_z_7_to_17_bounds`), and all `8` `hexFib8` signatures
  (`scaled_hexFib8_bounds`).

`FiniteCertificates` isolates ONLY the explicit finite computations to be discharged
inside Lean 4 in **Plan B, Package 2**:
1. bounded `n = 1` integer boxes (`c ≤ primBoxCap K z s`);
2. the 13 intermediate `n = 1` char-0 resultant signatures (`PrimitiveElementary.small13`);
3. bounded `n ≥ 2` integer boxes (`c ≤ scaledBoxCap K z s`, and `n ≤ 161` for `(7, 6, 2)`);
4. the 11 Runge signatures (`Reduction.runge11`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Jesmanowicz

/-- Unconditional global cyclic height inequality instantiated directly from `openai/math`. -/
theorem globalHeight : OAI.NumberTheory.Beal.Cyclic.Global OAI.NumberTheory.Beal.Cyclic.Shape.Local :=
  OAI.NumberTheory.Beal.Cyclic.global_of_spectral
    @OAI.NumberTheory.Beal.Spectral.inequality
    OAI.NumberTheory.Beal.Cyclic.localBridge

/-- Explicit `c` upper bound for every remaining bounded primitive `n = 1` box. -/
def primBoxCap (K z s : ℕ) : ℕ :=
  if s = 1 ∧ z = 8 then 4450000
  else if z ≤ 8 ∧ (z < 2 * s ∨ (s < z ∧ 2 * (z - s) + 2 ≤ K) ∨ K = z + 1) then 7168
  else if s = 1 ∧ z = 9 then 1290
  else if s = 1 ∧ z = 10 then 115
  else if s = 1 ∧ 11 ≤ z then 35
  else if s = 2 ∧ z = 7 then 1520
  else if s = 2 ∧ z = 8 then 110
  else if s = 2 ∧ 9 ≤ z then 33
  else if 3 ≤ s ∧ z = 6 then 500
  else if 3 ≤ s ∧ 7 ≤ z then 75
  else 7168

/-- Explicit `c` upper bound for every remaining bounded scaled `n ≥ 2` box. -/
def scaledBoxCap (K z s : ℕ) : ℕ :=
  if 12 ≤ z then 18
  else if z = 11 then 37
  else if z = 10 then 127
  else if z = 9 then 1719
  else if z = 8 ∧ s = 1 ∧ K = 9 then 7500000
  else if z = 8 ∧ s = 1 ∧ 10 ≤ K then 640000
  else if z = 8 ∧ s = 4 ∧ K = 9 then 700000
  else if z = 8 ∧ s = 4 ∧ 10 ≤ K then 205
  else if z = 8 then 245
  else if z = 7 ∧ s = 2 then 1900
  else if z = 7 then 75
  else if (K, z, s) = (6, 5, 4) then 1150
  else if (K, z, s) = (7, 5, 3) then 3750
  else if (K, z, s) = (7, 5, 4) then 1700
  else if (K, z, s) = (7, 6, 2) then 700000000
  else if (K, z, s) = (7, 6, 4) then 200000
  else if (K, z, s) = (7, 6, 5) then 930
  else if (K, z, s) = (8, 6, 5) then 145
  else if (K, z, s) = (10, 6, 4) then 145
  else 0

/-- Sharply bounded finite certificates remaining for Plan B, Package 2.
    100% of the infinite mathematics (`z → ∞`, `c → ∞`, `n → ∞`, `gcd12`, `rK18`, `beal6`,
    Lemmas 2.1/2.2/2.3, and all `Global.hex`/`Fiber` caps) is already proved unconditionally. -/
structure FiniteCertificates : Prop where
  /-- Bounded primitive `n = 1` boxes (`3 ≤ z ≤ 18`, `c ≤ primBoxCap K z s`). -/
  prim_bounded :
    ∀ U V c K z s : ℕ, Elementary.PythPrim U V c →
      3 ≤ z → z ≤ 18 → z < K → 1 ≤ s →
      c ≤ primBoxCap K z s →
      U ^ K + V ^ s = c ^ z → False
  /-- The 13 intermediate `n = 1` signatures discharged by char-0 Bézout certs in Package 2. -/
  prim_char0_13 :
    ∀ U V c K z s : ℕ, Elementary.PythPrim U V c →
      (K, z, s) ∈ PrimitiveElementary.small13 →
      U ^ K + V ^ s = c ^ z → False
  /-- Bounded scaled `n ≥ 2` boxes (`5 ≤ z ≤ 17`, `c ≤ scaledBoxCap K z s`, `n ≤ 161` for `(7,6,2)`). -/
  scaled_bounded :
    ∀ a b c n K z s U V1 V2 : ℕ, Elementary.PythPrim a b c → 2 ≤ n →
      Elementary.ScaledReduced a b c n K z s U V1 V2 →
      5 ≤ z → z ≤ 17 →
      c ≤ scaledBoxCap K z s →
      ((K, z, s) = (7, 6, 2) → n ≤ 161) → False
  /-- The 11 Runge signatures discharged by Rouché–Cauchy certs in Package 2. -/
  scaled_runge_11 :
    ∀ a b c n K z s U V1 V2 : ℕ, Elementary.PythPrim a b c → 2 ≤ n →
      Elementary.ScaledReduced a b c n K z s U V1 V2 →
      (K, z, s) ∈ Reduction.runge11 → False

private lemma prim_cap_of_ge8 {K z s c : ℕ}
    (hs1 : 1 ≤ s) (hz8 : 8 ≤ z)
    (hsec53 : ¬(z ≤ 8 ∧ (z < 2 * s ∨ (s < z ∧ 2 * (z - s) + 2 ≤ K))))
    (hbounds :
      (s = 1 ∧ z = 8 → c ≤ 4450000) ∧
      (s = 1 ∧ z = 9 → c ≤ 1290) ∧
      (s = 1 ∧ z = 10 → c ≤ 115) ∧
      (s = 1 ∧ 11 ≤ z → c ≤ 35) ∧
      (s = 2 ∧ z = 7 → c ≤ 1520) ∧
      (s = 2 ∧ z = 8 → c ≤ 110) ∧
      (s = 2 ∧ 9 ≤ z → c ≤ 33) ∧
      (3 ≤ s ∧ z = 6 → c ≤ 500) ∧
      (3 ≤ s ∧ 7 ≤ z → c ≤ 75)) :
    c ≤ primBoxCap K z s := by
  unfold primBoxCap
  by_cases h1 : s = 1 ∧ z = 8
  · rw [if_pos h1]; exact hbounds.1 h1
  rw [if_neg h1]
  by_cases h2 : z ≤ 8 ∧ (z < 2 * s ∨ (s < z ∧ 2 * (z - s) + 2 ≤ K) ∨ K = z + 1)
  · rw [if_pos h2]
    rcases h2.2 with hl | hr | _
    · exact absurd ⟨h2.1, Or.inl hl⟩ hsec53
    · exact absurd ⟨h2.1, Or.inr hr⟩ hsec53
    · have : s = 2 ∨ 3 ≤ s := by omega
      rcases this with rfl | hs3
      · exact (hbounds.2.2.2.2.2.1 ⟨rfl, by omega⟩).trans (by norm_num)
      · exact (hbounds.2.2.2.2.2.2.2.2 ⟨hs3, by omega⟩).trans (by norm_num)
  rw [if_neg h2]
  by_cases h3 : s = 1 ∧ z = 9
  · rw [if_pos h3]; exact hbounds.2.1 h3
  rw [if_neg h3]
  by_cases h4 : s = 1 ∧ z = 10
  · rw [if_pos h4]; exact hbounds.2.2.1 h4
  rw [if_neg h4]
  by_cases h5 : s = 1 ∧ 11 ≤ z
  · rw [if_pos h5]; exact hbounds.2.2.2.1 h5
  rw [if_neg h5, if_neg (show ¬(s = 2 ∧ z = 7) by omega)]
  by_cases h7 : s = 2 ∧ z = 8
  · rw [if_pos h7]; exact hbounds.2.2.2.2.2.1 h7
  rw [if_neg h7]
  by_cases h8 : s = 2 ∧ 9 ≤ z
  · rw [if_pos h8]; exact hbounds.2.2.2.2.2.2.1 h8
  rw [if_neg h8, if_neg (show ¬(3 ≤ s ∧ z = 6) by omega)]
  have h10 : 3 ≤ s ∧ 7 ≤ z := by omega
  rw [if_pos h10]
  exact hbounds.2.2.2.2.2.2.2.2 h10

private lemma prim_cap_of_7s2 {K z s c : ℕ}
    (h7s2 : z = 7 ∧ s ≥ 2) (h2s : 2 * s ≤ z) (hK_lt : K < 2 * (z - s) + 2) (hKz1 : K ≠ z + 1)
    (hb2 : s = 2 ∧ z = 7 → c ≤ 1520) (hb3 : 3 ≤ s ∧ 7 ≤ z → c ≤ 75) :
    c ≤ primBoxCap K z s := by
  unfold primBoxCap
  have hnh2 : ¬(z ≤ 8 ∧ (z < 2 * s ∨ (s < z ∧ 2 * (z - s) + 2 ≤ K) ∨ K = z + 1)) := by
    rintro ⟨_, hl | hr | hKz'⟩ <;> omega
  rw [if_neg (show ¬(s = 1 ∧ z = 8) by omega), if_neg hnh2,
    if_neg (show ¬(s = 1 ∧ z = 9) by omega), if_neg (show ¬(s = 1 ∧ z = 10) by omega),
    if_neg (show ¬(s = 1 ∧ 11 ≤ z) by omega)]
  by_cases h6 : s = 2 ∧ z = 7
  · rw [if_pos h6]; exact hb2 h6
  rw [if_neg h6, if_neg (show ¬(s = 2 ∧ z = 8) by omega),
    if_neg (show ¬(s = 2 ∧ 9 ≤ z) by omega), if_neg (show ¬(3 ≤ s ∧ z = 6) by omega)]
  have h10 : 3 ≤ s ∧ 7 ≤ z := by omega
  rw [if_pos h10]
  exact hb3 h10

private lemma mem_small13_of_bounds {K z s : ℕ}
    (hz3 : 3 ≤ z) (hz7 : z ≤ 7) (hs1 : 1 ≤ s) (h2s : 2 * s ≤ z)
    (hKz : z < K) (hK_lt : K < 2 * (z - s) + 2)
    (hKz1 : K ≠ z + 1) (hK2z : K ≠ 2 * z - 1) (h7s2 : ¬(z = 7 ∧ s ≥ 2)) :
    (K, z, s) ∈ PrimitiveElementary.small13 := by
  have hz_cases : z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 := by clear h7s2; omega
  rcases hz_cases with rfl | rfl | rfl | rfl | rfl
  · clear h7s2; omega
  · have hs_eq : s = 1 := by clear h7s2; omega
    subst hs_eq
    have hK_eq : K = 6 := by clear h7s2; omega
    subst hK_eq; decide
  · have hs12 : s = 1 ∨ s = 2 := by clear h7s2; omega
    rcases hs12 with rfl | rfl
    · have hK_eq : K = 7 ∨ K = 8 := by clear h7s2; omega
      rcases hK_eq with rfl | rfl <;> decide
    · have hK_eq : K = 7 := by clear h7s2; omega
      subst hK_eq; decide
  · have hs123 : s = 1 ∨ s = 2 ∨ s = 3 := by clear h7s2; omega
    rcases hs123 with rfl | rfl | rfl
    · have hK_eq : K = 8 ∨ K = 9 ∨ K = 10 := by clear h7s2; omega
      rcases hK_eq with rfl | rfl | rfl <;> decide
    · have hK_eq : K = 8 ∨ K = 9 := by clear h7s2; omega
      rcases hK_eq with rfl | rfl <;> decide
    · clear h7s2; omega
  · have hs_lt2 : ¬(s ≥ 2) := fun h => h7s2 ⟨rfl, h⟩
    clear h7s2
    have hs_eq : s = 1 := by omega
    subst hs_eq
    have hK_eq : K = 9 ∨ K = 10 ∨ K = 11 ∨ K = 12 := by omega
    rcases hK_eq with rfl | rfl | rfl | rfl <;> decide

private lemma scaled_cap_of_7_to_17 {K z s c : ℕ}
    (hz7 : 7 ≤ z) (hKz : z < K) (hs1 : 1 ≤ s) (hs71 : ¬(z = 7 ∧ s = 1))
    (hb :
      (12 ≤ z → c ≤ 18) ∧
      (z = 11 → c ≤ 37) ∧
      (z = 10 → c ≤ 127) ∧
      (z = 9 → c ≤ 1719) ∧
      (z = 8 ∧ s = 1 ∧ K = 9 → c ≤ 7500000) ∧
      (z = 8 ∧ s = 1 ∧ 10 ≤ K → c ≤ 640000) ∧
      (z = 8 ∧ s = 4 ∧ K = 9 → c ≤ 700000) ∧
      (z = 8 ∧ s = 4 ∧ 10 ≤ K → c ≤ 205) ∧
      (z = 8 ∧ s ≠ 1 ∧ s ≠ 4 → c ≤ 245) ∧
      (z = 7 ∧ s = 2 → c ≤ 1900) ∧
      (z = 7 ∧ 3 ≤ s → c ≤ 75)) :
    c ≤ scaledBoxCap K z s := by
  unfold scaledBoxCap
  by_cases h1 : 12 ≤ z
  · rw [if_pos h1]; exact hb.1 h1
  rw [if_neg h1]
  by_cases h2 : z = 11
  · rw [if_pos h2]; exact hb.2.1 h2
  rw [if_neg h2]
  by_cases h3 : z = 10
  · rw [if_pos h3]; exact hb.2.2.1 h3
  rw [if_neg h3]
  by_cases h4 : z = 9
  · rw [if_pos h4]; exact hb.2.2.2.1 h4
  rw [if_neg h4]
  by_cases h5 : z = 8 ∧ s = 1 ∧ K = 9
  · rw [if_pos h5]; exact hb.2.2.2.2.1 h5
  rw [if_neg h5]
  by_cases h6 : z = 8 ∧ s = 1 ∧ 10 ≤ K
  · rw [if_pos h6]; exact hb.2.2.2.2.2.1 h6
  rw [if_neg h6]
  by_cases h7 : z = 8 ∧ s = 4 ∧ K = 9
  · rw [if_pos h7]; exact hb.2.2.2.2.2.2.1 h7
  rw [if_neg h7]
  by_cases h8 : z = 8 ∧ s = 4 ∧ 10 ≤ K
  · rw [if_pos h8]; exact hb.2.2.2.2.2.2.2.1 h8
  rw [if_neg h8]
  by_cases h9 : z = 8
  · rw [if_pos h9]
    have hsne1 : s ≠ 1 := by
      intro hs1'
      by_cases hK9 : K = 9
      · exact h5 ⟨h9, hs1', hK9⟩
      · exact h6 ⟨h9, hs1', by clear h5 h6 h7 h8 hs71 hb; omega⟩
    have hsne4 : s ≠ 4 := by
      intro hs4'
      by_cases hK9 : K = 9
      · exact h7 ⟨h9, hs4', hK9⟩
      · exact h8 ⟨h9, hs4', by clear h5 h6 h7 h8 hs71 hb; omega⟩
    exact hb.2.2.2.2.2.2.2.2.1 ⟨h9, hsne1, hsne4⟩
  rw [if_neg h9]
  by_cases h10 : z = 7 ∧ s = 2
  · rw [if_pos h10]; exact hb.2.2.2.2.2.2.2.2.2.1 h10
  rw [if_neg h10]
  have h11 : z = 7 := by clear h5 h6 h7 h8 h10 hs71 hb; omega
  have hs3 : 3 ≤ s := by
    have hsne1 : s ≠ 1 := fun h => hs71 ⟨h11, h⟩
    have hsne2 : s ≠ 2 := fun h => h10 ⟨h11, h⟩
    clear h5 h6 h7 h8 h10 hs71 hb
    omega
  rw [if_pos h11]
  exact hb.2.2.2.2.2.2.2.2.2.2 ⟨h11, hs3⟩

private lemma scaled_z_le_6_elim (certs : FiniteCertificates)
    {a b c n K z s U V1 V2 : ℕ}
    (hprim : Elementary.PythPrim a b c) (hn2 : 2 ≤ n)
    (hr : Elementary.ScaledReduced a b c n K z s U V1 V2)
    (hz6 : z ≤ 6) : False := by
  have hz2 : 2 ≤ z := by have := hr.hs_pos; have := hr.hs_lt_z; omega
  have hmem55 : (K, z, s) ∈ Reduction.all55 := by
    unfold Reduction.all55
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    refine ⟨z, ⟨z - 2, by omega, by omega⟩,
      s, ⟨s - 1, by have := hr.hs_pos; have := hr.hs_lt_z; omega, by have := hr.hs_pos; omega⟩,
      K, ⟨K - (z + 1), by have := hr.hz_lt_K; have := hr.hK_le; omega, by have := hr.hz_lt_K; omega⟩,
      rfl, rfl, rfl⟩
  have hcov := Reduction.partition_55_cover
  rw [List.all_eq_true] at hcov
  have hrow := hcov (K, z, s) hmem55
  have hcov_mem :
      (K, z, s) ∈ Reduction.gcd12 ∨ (K, z, s) ∈ Reduction.rK18 ∨
      (K, z, s) ∈ Reduction.beal6 ∨ (K, z, s) ∈ Reduction.hexFib8 ∨
      (K, z, s) ∈ Reduction.runge11 := by
    simpa [or_assoc] using hrow
  rcases hcov_mem with h1 | h2 | h3 | h4 | h5
  · exact ScaledElementary.scaled_gcd12_elim hr h1
  · exact ScaledElementary.scaled_rK18_elim hprim hn2 hr h2
  · exact Elementary.scaled_beal_elim hprim hn2 hr h3
  · have hb := HexFiberAnalytic.scaled_hexFib8_bounds hprim hn2 hr h4
    have hmem_exp := h4
    simp only [Reduction.hexFib8, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_exp
    have h56 : 5 ≤ z ∧ z ≤ 6 := by
      rcases hmem_exp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
    have hcap : c ≤ scaledBoxCap K z s := by
      rcases hmem_exp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [show scaledBoxCap 6 5 4 = 1150 by decide]; exact hb.1 rfl
      · rw [show scaledBoxCap 7 5 3 = 3750 by decide]; exact hb.2.1 rfl
      · rw [show scaledBoxCap 7 5 4 = 1700 by decide]; exact hb.2.2.1 rfl
      · rw [show scaledBoxCap 7 6 2 = 700000000 by decide]; exact (hb.2.2.2.1 rfl).1
      · rw [show scaledBoxCap 7 6 4 = 200000 by decide]; exact hb.2.2.2.2.1 rfl
      · rw [show scaledBoxCap 7 6 5 = 930 by decide]; exact hb.2.2.2.2.2.1 rfl
      · rw [show scaledBoxCap 8 6 5 = 145 by decide]; exact hb.2.2.2.2.2.2.1 rfl
      · rw [show scaledBoxCap 10 6 4 = 145 by decide]; exact hb.2.2.2.2.2.2.2 rfl
    exact certs.scaled_bounded a b c n K z s U V1 V2 hprim hn2 hr h56.1 (h56.2.trans (by norm_num)) hcap
      (fun h => (hb.2.2.2.1 h).2)
  · exact certs.scaled_runge_11 a b c n K z s U V1 V2 hprim hn2 hr h5

private lemma prim_z_ge_three_elim (certs : FiniteCertificates)
    {U V c K z s : ℕ} (hp : Elementary.PythPrim U V c)
    (hz3 : 3 ≤ z) (hKz : z < K) (hs1 : 1 ≤ s)
    (heq : U ^ K + V ^ s = c ^ z) : False := by
  by_cases hz19 : 19 ≤ z
  · exact HexFiberAnalytic.primitive_z_ge_19_elim hp hz19 hKz hs1 heq
  have hz18 : z ≤ 18 := by omega
  by_cases hz_eq18 : z = 18
  · by_cases hs2 : 2 ≤ s
    · exact HexFiberAnalytic.primitive_z_ge_18_s_ge_2_elim hp (by omega) hKz hs2 heq
    · have hs_eq1 : s = 1 := by omega
      have hbd := (HexFiberAnalytic.primitive_hex_c_bounds hp (by omega) hz18 hKz hs1 heq).2.2.2.1 ⟨hs_eq1, by omega⟩
      have hcap : c ≤ primBoxCap K z s := by
        subst hz_eq18 hs_eq1
        unfold primBoxCap
        rw [if_neg (by omega), if_neg (fun h => by have := h.1; omega),
          if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        exact hbd
      exact certs.prim_bounded U V c K z s hp hz3 hz18 hKz hs1 hcap heq
  -- Now 3 ≤ z ≤ 17
  have hz17 : z ≤ 17 := by omega
  by_cases hsec53 : z ≤ 8 ∧ (z < 2 * s ∨ (s < z ∧ 2 * (z - s) + 2 ≤ K))
  · have h7168 := PrimitiveElementary.primitive_sec53_c_le_7168 hp hz3 hsec53.1 hKz hs1 hsec53.2 heq
    have hcap : c ≤ primBoxCap K z s := by
      unfold primBoxCap
      by_cases h1 : s = 1 ∧ z = 8
      · rw [if_pos h1]; omega
      · rw [if_neg h1, if_pos ⟨hsec53.1, hsec53.2.elim Or.inl (fun h => Or.inr (Or.inl h))⟩]
        exact h7168
    exact certs.prim_bounded U V c K z s hp hz3 hz18 hKz hs1 hcap heq
  by_cases hz8 : 8 ≤ z
  · have hbounds := HexFiberAnalytic.primitive_hex_c_bounds hp (by omega) hz18 hKz hs1 heq
    have hcap := prim_cap_of_ge8 hs1 hz8 hsec53 hbounds
    exact certs.prim_bounded U V c K z s hp hz3 hz18 hKz hs1 hcap heq
  -- Now 3 ≤ z ≤ 7, 2 * s ≤ z, s < z, K < 2 * (z - s) + 2
  have hz7 : z ≤ 7 := by omega
  have h2s : 2 * s ≤ z := by
    by_contra hgt; push Not at hgt
    exact hsec53 ⟨by omega, Or.inl hgt⟩
  have hsz : s < z := by omega
  have hK_lt : K < 2 * (z - s) + 2 := by
    by_contra hge; push Not at hge
    exact hsec53 ⟨by omega, Or.inr ⟨hsz, hge⟩⟩
  by_cases hKz1 : K = z + 1
  · subst hKz1
    have h7168 := Elementary.primitive_K_eq_z_add_one_bound hp hz3 (by omega) hs1 hsz heq
    have hcap : c ≤ primBoxCap (z + 1) z s := by
      unfold primBoxCap
      by_cases h1 : s = 1 ∧ z = 8
      · omega
      · rw [if_neg h1, if_pos ⟨by omega, Or.inr (Or.inr rfl)⟩]
        exact h7168
    exact certs.prim_bounded U V c (z + 1) z s hp hz3 hz18 hKz hs1 hcap heq
  by_cases hK2z : K = 2 * z - 1
  · have hs_eq1 : s = 1 := by omega
    subst hK2z hs_eq1
    exact PrimitiveElementary.primitive_K_eq_2z_sub_1_elim_3_to_8 hp hz3 (by omega) (by simpa using heq)
  -- Remaining 3 ≤ z ≤ 7, z + 1 < K < 2 * z - 1, 2 * s ≤ z, K < 2 * (z - s) + 2
  by_cases h7s2 : z = 7 ∧ s ≥ 2
  · have hbounds := HexFiberAnalytic.primitive_hex_c_bounds hp (by omega) hz18 hKz hs1 heq
    have hcap := prim_cap_of_7s2 h7s2 h2s hK_lt hKz1 hbounds.2.2.2.2.1 hbounds.2.2.2.2.2.2.2.2
    exact certs.prim_bounded U V c K z s hp hz3 hz18 hKz hs1 hcap heq
  · exact certs.prim_char0_13 U V c K z s hp (mem_small13_of_bounds hz3 hz7 hs1 h2s hKz hK_lt hKz1 hK2z h7s2) heq

/-- Main theorem statement (General Jeśmanowicz Conjecture, 1956):
    For every positive integer Pythagorean triple `(X, Y, W)` with `X^2 + Y^2 = W^2`,
    the unique positive integer solution of `X^x + Y^y = W^z` is `(x, y, z) = (2, 2, 2)`. -/
theorem jesmanowicz_general (certs : FiniteCertificates)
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
      rw [hX', hY', hW', mul_pow, mul_pow, mul_pow] at hpyth
      linarith
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hn_pos 2) this
  have hprim : Elementary.PythPrim a b c := ⟨ha, hb, hc, hcop, hpyth'⟩
  rw [hX', hY', hW'] at heq
  by_cases hn1 : n = 1
  · rw [hn1] at heq
    simp only [mul_one] at heq
    by_cases hz2 : z ≤ 2
    · exact Elementary.primitive_z_le_two hprim hx hy hz hz2 heq
    · have hz3 : 3 ≤ z := by omega
      have hK := Elementary.primitive_z_ge_three_K_gt_z hprim hz3 heq
      rcases le_total x y with hxy | hyx
      · have hKz : z < y := by simpa [max_eq_right hxy] using hK
        have hp_sw : Elementary.PythPrim b a c :=
          ⟨hb, ha, hc, hcop.symm, by linarith [hpyth']⟩
        exact False.elim (prim_z_ge_three_elim certs hp_sw hz3 hKz hx (by linarith))
      · have hKz : z < x := by simpa [max_eq_left hyx] using hK
        exact False.elim (prim_z_ge_three_elim certs hprim hz3 hKz hy heq)
  · have hn2 : 2 ≤ n := by omega
    rcases Elementary.scaled_reduction hprim hn2 hx hy hz heq with h222 | ⟨K, s, U, V1, V2, hr⟩
    · exact h222
    · exfalso
      by_cases hz18 : 18 ≤ z
      · exact HexFiberAnalytic.scaled_z_ge_18_elim hprim hn2 hz18 hr
      by_cases hz7 : 7 ≤ z
      · by_cases hs71 : z = 7 ∧ s = 1
        · rcases hs71 with ⟨rfl, rfl⟩
          exact HexFiberAnalytic.scaled_z7_s1_elim hprim hn2 hr
        · have hb := HexFiberAnalytic.scaled_z_7_to_17_bounds hprim hn2 hz7 (by omega) hr
          have hcap := scaled_cap_of_7_to_17 hz7 hr.hz_lt_K hr.hs_pos hs71 hb
          exact certs.scaled_bounded a b c n K z s U V1 V2 hprim hn2 hr (by omega) (by omega) hcap
            (fun h => by simp only [Prod.mk.injEq] at h; omega)
      exact scaled_z_le_6_elim certs hprim hn2 hr (by omega)

end Jesmanowicz
