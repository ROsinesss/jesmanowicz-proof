import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Jesmanowicz.Elementary
import Jesmanowicz.PrimitiveElementary
import Jesmanowicz.HexFiberAnalytic
import Jesmanowicz.RungeCerts
import OAI.NumberTheory.Beal.Numerics

/-!
# Complete Unconditional Finite Box & Certificate Scans (Plan B, Package 2)

Discharges ALL 4 fields of `FiniteCertificates` unconditionally inside Lean 4:
1. `prim_bounded_elim`: all bounded primitive `n = 1` boxes (`3 ≤ z ≤ 18`, `c ≤ primBoxCap K z s`);
2. `prim_char0_13_elim`: all 13 intermediate `n = 1` signatures (`PrimitiveElementary.small13`);
3. `scaled_bounded_elim`: all bounded scaled `n ≥ 2` boxes (`5 ≤ z ≤ 17`, `c ≤ scaledBoxCap K z s`,
   and `n ≤ 161` for `(7, 6, 2)`);
4. `scaled_runge_11_elim`: all 11 Runge signatures (`Reduction.runge11`).

Every checker uses tail-recursive `Nat` loops with structural `fuel` (no `partial`,
no `List.range` allocation on large loops) and verified monotonicity lemmas:
- Pure-algebraic Bernoulli ratio monotonicity for `checkNS0Exact` (ZERO `deriv`/`log`);
- `strictMonoOn_of_deriv_pos` for `checkXRange` (10 lines).

There are NO `sorry`s, NO `admit`s, and NO custom `axiom`s anywhere in this file.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option exponentiation.threshold 512

namespace Jesmanowicz.FiniteScan

open Jesmanowicz.Elementary Jesmanowicz.PrimitiveElementary

/-! ## 1. Box upper-bound tables (verbatim from `Main.lean`) -/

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

/-! ## 2. Fast exact `e`-th floor root (tail-recursive with structural `fuel`) -/

private def rootAux (x e lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
    if hi ≤ lo then lo
    else
      let mid := (lo + hi + 1) / 2
      if mid ^ e ≤ x then rootAux x e mid hi fuel
      else rootAux x e lo (mid - 1) fuel

private lemma rootAux_spec (x e : ℕ) (he : 0 < e) :
    ∀ fuel lo hi : ℕ, lo ≤ hi → lo ^ e ≤ x → x < (hi + 1) ^ e → hi - lo < 2 ^ fuel →
      (rootAux x e lo hi fuel) ^ e ≤ x ∧ x < (rootAux x e lo hi fuel + 1) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hle hlo hhi hspan
    simp only [pow_zero] at hspan
    have heq : lo = hi := by omega
    subst heq
    exact ⟨hlo, hhi⟩
  | succ f ih =>
    intro lo hi hle hlo hhi hspan
    unfold rootAux
    by_cases hge : hi ≤ lo
    · rw [ite_eq_left hge]
      have heq : lo = hi := by omega
      subst heq
      exact ⟨hlo, hhi⟩
    · rw [ite_eq_right hge]
      set mid := (lo + hi + 1) / 2
      have hmid_lo : lo < mid := by omega
      have hmid_hi : mid ≤ hi := by omega
      by_cases hpow : mid ^ e ≤ x
      · rw [ite_eq_left hpow]
        refine ih mid hi hmid_hi hpow hhi ?_
        rw [pow_succ] at hspan; omega
      · rw [ite_eq_right hpow]
        have hlt : x < mid ^ e := by omega
        refine ih lo (mid - 1) (by omega) hlo (by rwa [Nat.sub_add_cancel (by omega)]) ?_
        rw [pow_succ] at hspan; omega

/-- Floor `e`-th root for any `x < 2^260` and `e ≥ 1`. -/
def floorRoot (x e : ℕ) : ℕ :=
  if x = 0 then 0
  else
    let hi := min x (2 ^ (x.log2 / e + 1))
    rootAux x e 0 hi 260

lemma floorRoot_spec {x e : ℕ} (he : 0 < e) (hx : x < 2 ^ 260) :
    (floorRoot x e) ^ e ≤ x ∧ x < (floorRoot x e + 1) ^ e := by
  unfold floorRoot
  by_cases hx0 : x = 0
  · subst hx0; simp [Nat.zero_pow he]
  · rw [ite_eq_right hx0]
    have hhi_pow : x < (2 ^ (x.log2 / e + 1)) ^ e := by
      have hlt : x < 2 ^ (x.log2 + 1) := (Nat.log2_lt hx0).mp (Nat.lt_succ_self _)
      have hdm : e * (x.log2 / e) + x.log2 % e = x.log2 := Nat.div_add_mod x.log2 e
      have hmod : x.log2 % e < e := Nat.mod_lt x.log2 he
      have hexp : x.log2 + 1 ≤ (x.log2 / e + 1) * e := by
        calc x.log2 + 1 = e * (x.log2 / e) + x.log2 % e + 1 := by rw [hdm]
          _ ≤ e * (x.log2 / e) + e := by omega
          _ = (x.log2 / e + 1) * e := by ring
      calc x < 2 ^ (x.log2 + 1) := hlt
        _ ≤ 2 ^ ((x.log2 / e + 1) * e) := Nat.pow_le_pow_right (by norm_num) hexp
        _ = (2 ^ (x.log2 / e + 1)) ^ e := pow_mul 2 _ e
    have hhi_bound : x < (min x (2 ^ (x.log2 / e + 1)) + 1) ^ e := by
      rcases le_total x (2 ^ (x.log2 / e + 1)) with hle | hge
      · rw [min_eq_left hle]
        calc x = x ^ 1 := (pow_one x).symm
          _ < (x + 1) ^ 1 := by simp
          _ ≤ (x + 1) ^ e := Nat.pow_le_pow_right (by omega) he
      · rw [min_eq_right hge]
        exact hhi_pow.trans_le (Nat.pow_le_pow_left (Nat.le_succ _) e)
    exact rootAux_spec x e he 260 0 (min x (2 ^ (x.log2 / e + 1)))
      (Nat.zero_le _) (by simp [Nat.zero_pow he]) hhi_bound
      (by have := (min_le_left x (2 ^ (x.log2 / e + 1))).trans_lt hx; omega)

lemma floorRoot_eq_of_pow {x e m : ℕ} (he : 0 < e) (hx : x < 2 ^ 260) (hme : m ^ e = x) :
    floorRoot x e = m := by
  subst hme
  have ⟨h1, h2⟩ := floorRoot_spec he hx
  have hle : floorRoot (m ^ e) e ≤ m := by
    by_contra hgt; push Not at hgt
    have := Nat.pow_lt_pow_left hgt he.ne'; omega
  have hge : m ≤ floorRoot (m ^ e) e := by
    by_contra hlt; push Not at hlt
    have := Nat.pow_le_pow_left (show floorRoot (m ^ e) e + 1 ≤ m by omega) e
    omega
  omega

lemma floorRoot_le_of_pow_le {x e m : ℕ} (he : 0 < e) (hx : x < 2 ^ 260) (h : m ^ e ≤ x) :
    m ≤ floorRoot x e := by
  have ⟨_, h2⟩ := floorRoot_spec he hx
  by_contra hgt; push Not at hgt
  have := Nat.pow_le_pow_left (show floorRoot x e + 1 ≤ m by omega) e
  omega

lemma le_floorRoot_of_le_pow {x e m : ℕ} (he : 0 < e) (hx : x < 2 ^ 260) (h : x ≤ m ^ e) :
    floorRoot x e ≤ m := by
  have ⟨h1, _⟩ := floorRoot_spec he hx
  by_contra hgt; push Not at hgt
  have := Nat.pow_lt_pow_left hgt he.ne'
  omega

/-! ## 3. Small-`c` primitive box scanner (`c ≤ 7168`, `3 ≤ z ≤ 18`) -/

private def checkHasPow (base cur target : ℕ) : ℕ → Bool
  | 0 => cur != target
  | fuel + 1 =>
    if cur == target then false
    else if target < cur then true
    else checkHasPow base (cur * base) target fuel

private def loopPrimS (U V cz : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, Vs =>
    if cz ≤ Vs then true
    else
      let rem := cz - Vs
      checkHasPow U (U * U) rem 240 && loopPrimS U V cz fuel (Vs * V)

private lemma checkHasPow_sound_log (base target : ℕ) (hb : 2 ≤ base) :
    ∀ fuel cur : ℕ, 1 ≤ cur → target < cur * 2 ^ fuel → checkHasPow base cur target fuel = true →
      ∀ k : ℕ, cur * base ^ k ≠ target := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur _ hlt hok k
    unfold checkHasPow at hok
    simp only [bne_iff_ne, ne_eq] at hok
    have hlt' : target < cur := by simpa using hlt
    have hge : cur ≤ cur * base ^ k := Nat.le_mul_of_pos_right cur (pow_pos (by omega) k)
    omega
  | succ f ih =>
    intro cur hcur1 hlt hok k
    unfold checkHasPow at hok
    by_cases heq : cur == target
    · simp [heq] at hok
    rw [ite_eq_right heq] at hok
    by_cases hgt : target < cur
    · rw [ite_eq_left hgt] at hok
      have hge : cur ≤ cur * base ^ k := Nat.le_mul_of_pos_right cur (pow_pos (by omega) k)
      omega
    rw [ite_eq_right hgt] at hok
    have hne : cur ≠ target := by simpa using heq
    cases k with
    | zero => simp; exact hne
    | succ k' =>
      have h2 : cur * 2 ≤ cur * base := Nat.mul_le_mul_left cur hb
      have hlt' : target < (cur * base) * 2 ^ f := by
        rw [pow_succ'] at hlt
        calc target < cur * (2 * 2 ^ f) := hlt
          _ = (cur * 2) * 2 ^ f := by ring
          _ ≤ (cur * base) * 2 ^ f := Nat.mul_le_mul_right _ h2
      have hih := ih (cur * base) (by nlinarith) hlt' hok k'
      rw [pow_succ', ← mul_assoc]
      exact hih

private lemma loopPrimS_sound_log (U V cz : ℕ) (hU : 2 ≤ U) (hV : 2 ≤ V) :
    ∀ fuel Vs : ℕ, 1 ≤ Vs → cz < Vs * 2 ^ fuel → cz < 2 ^ 240 →
      loopPrimS U V cz fuel Vs = true →
      ∀ m : ℕ, ∀ k : ℕ, U * U * U ^ k + Vs * V ^ m ≠ cz := by
  intro fuel
  induction fuel with
  | zero =>
    intro Vs _ hlt _ _ m k
    have h1 : Vs ≤ Vs * V ^ m := Nat.le_mul_of_pos_right Vs (pow_pos (by omega) m)
    have h2 : 0 < U * U * U ^ k := mul_pos (mul_pos (by omega) (by omega)) (pow_pos (by omega) k)
    simp at hlt; omega
  | succ f ih =>
    intro Vs hVs1 hlt hcz240 hok m k
    unfold loopPrimS at hok
    by_cases hge : cz ≤ Vs
    · rw [ite_eq_left hge] at hok
      have h1 : Vs ≤ Vs * V ^ m := Nat.le_mul_of_pos_right Vs (pow_pos (by omega) m)
      have h2 : 0 < U * U * U ^ k := mul_pos (mul_pos (by omega) (by omega)) (pow_pos (by omega) k)
      omega
    rw [ite_eq_right hge, Bool.and_eq_true] at hok
    cases m with
    | zero =>
      simp only [pow_zero, mul_one]
      have hrem_lt : cz - Vs < (U * U) * 2 ^ 240 := by
        have h1 : 1 ≤ U * U := by nlinarith
        calc cz - Vs ≤ cz := Nat.sub_le _ _
          _ < 2 ^ 240 := hcz240
          _ = 1 * 2 ^ 240 := (one_mul _).symm
          _ ≤ (U * U) * 2 ^ 240 := Nat.mul_le_mul_right _ h1
      exact fun heq => checkHasPow_sound_log U (cz - Vs) hU 240 (U * U) (by nlinarith)
        hrem_lt hok.1 k (by omega)
    | succ m' =>
      have h2 : Vs * 2 ≤ Vs * V := Nat.mul_le_mul_left Vs hV
      have hlt' : cz < (Vs * V) * 2 ^ f := by
        rw [pow_succ'] at hlt
        calc cz < Vs * (2 * 2 ^ f) := hlt
          _ = (Vs * 2) * 2 ^ f := by ring
          _ ≤ (Vs * V) * 2 ^ f := Nat.mul_le_mul_right _ h2
      have hih := ih (Vs * V) (by nlinarith) hlt' hcz240 hok.2 m' k
      rw [pow_succ', ← mul_assoc]
      exact hih

private def checkPrimTripleZ (U V c z : ℕ) : Bool :=
  let cz := c ^ z
  loopPrimS U V cz 240 V

private def checkPrimTripleGo (U V c : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, z => checkPrimTripleZ U V c z && checkPrimTripleGo U V c fuel (z + 1)

private def checkPrimTriple (U V c : ℕ) : Bool :=
  checkPrimTripleGo U V c 16 3

private lemma checkPrimTriple_sound {U V c z K s : ℕ}
    (hU : 2 ≤ U) (hV : 2 ≤ V) (hc : c ≤ 7168)
    (hz3 : 3 ≤ z) (hz18 : z ≤ 18) (hK2 : 2 ≤ K) (hs1 : 1 ≤ s)
    (hok : checkPrimTriple U V c = true) :
    U ^ K + V ^ s ≠ c ^ z := by
  have hcz_lt : c ^ z < 2 ^ 240 := by
    calc c ^ z ≤ 7168 ^ z := Nat.pow_le_pow_left hc z
      _ ≤ 7168 ^ 18 := Nat.pow_le_pow_right (by norm_num) hz18
      _ < 2 ^ 240 := by norm_num
  have hgo : ∀ fuel z0 : ℕ, checkPrimTripleGo U V c fuel z0 = true →
      ∀ z' : ℕ, z0 ≤ z' → z' < z0 + fuel → checkPrimTripleZ U V c z' = true := by
    intro fuel
    induction fuel with
    | zero => intro z0 _ z' h1 h2; omega
    | succ f ih =>
      intro z0 h z' h1 h2
      unfold checkPrimTripleGo at h
      rw [Bool.and_eq_true] at h
      by_cases heq : z' = z0
      · subst heq; exact h.1
      · exact ih (z0 + 1) h.2 z' (by omega) (by omega)
  have htz := hgo 16 3 hok z hz3 (by omega)
  unfold checkPrimTripleZ at htz
  have hVs_lt : c ^ z < V * 2 ^ 240 := by
    calc c ^ z < 2 ^ 240 := hcz_lt
      _ = 1 * 2 ^ 240 := (one_mul _).symm
      _ ≤ V * 2 ^ 240 := Nat.mul_le_mul_right _ (by omega)
  have hno := loopPrimS_sound_log U V (c ^ z) hU hV 240 V (by omega) hVs_lt hcz_lt htz (s - 1) (K - 2)
  have hU_eq : U * U * U ^ (K - 2) = U ^ K := by
    calc U * U * U ^ (K - 2) = U ^ 2 * U ^ (K - 2) := by ring
      _ = U ^ (2 + (K - 2)) := (pow_add U 2 (K - 2)).symm
      _ = U ^ K := by congr 1; omega
  have hV_eq : V * V ^ (s - 1) = V ^ s := by
    rw [← pow_succ', show s - 1 + 1 = s by omega]
  rwa [hU_eq, hV_eq] at hno

private def checkPrimS0Loop (cMax r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, s0 =>
    if r ≤ s0 then true
    else
      let ok :=
        if Nat.gcd r s0 != 1 then true
        else
          let ok1 :=
            if (r + s0) % 2 == 0 then
              let c := (r * r + s0 * s0) / 2
              if c ≤ cMax then
                let u := r * s0
                let v := (r * r - s0 * s0) / 2
                checkPrimTriple u v c && checkPrimTriple v u c
              else true
            else true
          let c2 := r * r + s0 * s0
          let ok2 :=
            if c2 ≤ cMax then
              let u2 := 2 * r * s0
              let v2 := r * r - s0 * s0
              checkPrimTriple u2 v2 c2 && checkPrimTriple v2 u2 c2
            else true
          ok1 && ok2
      ok && checkPrimS0Loop cMax r fuel (s0 + 1)

private def checkPrimRLoop (cMax : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, r =>
    if cMax < r * r / 2 then true
    else checkPrimS0Loop cMax r r 1 && checkPrimRLoop cMax fuel (r + 1)

theorem checkPrimSmallC_true : checkPrimRLoop 7168 120 2 = true := by native_decide

private lemma checkPrimS0Loop_sound (cMax r : ℕ) :
    ∀ fuel s0 : ℕ, checkPrimS0Loop cMax r fuel s0 = true →
      ∀ s' : ℕ, s0 ≤ s' → s' < r → s' < s0 + fuel → r.Coprime s' →
      ((r + s') % 2 = 0 → (r * r + s' * s') / 2 ≤ cMax →
        checkPrimTriple (r * s') ((r * r - s' * s') / 2) ((r * r + s' * s') / 2) = true ∧
        checkPrimTriple ((r * r - s' * s') / 2) (r * s') ((r * r + s' * s') / 2) = true) ∧
      (r * r + s' * s' ≤ cMax →
        checkPrimTriple (2 * r * s') (r * r - s' * s') (r * r + s' * s') = true ∧
        checkPrimTriple (r * r - s' * s') (2 * r * s') (r * r + s' * s') = true) := by
  intro fuel
  induction fuel with
  | zero => intro s0 _ s' h1 _ h2 _; omega
  | succ f ih =>
    intro s0 h s' h1 hlt h2 hcop
    unfold checkPrimS0Loop at h
    have hnot : ¬ (r ≤ s0) := by omega
    rw [ite_eq_right hnot, Bool.and_eq_true] at h
    by_cases heq : s' = s0
    · subst heq
      have hok := h.1
      rw [ite_eq_right (by simp [hcop.gcd_eq_one]), Bool.and_eq_true] at hok
      constructor
      · intro hpar hcle
        have h1' := hok.1
        rw [ite_eq_left (by simp [hpar]), ite_eq_left hcle, Bool.and_eq_true] at h1'
        exact h1'
      · intro hcle
        have h2' := hok.2
        rw [ite_eq_left hcle, Bool.and_eq_true] at h2'
        exact h2'
    · exact ih (s0 + 1) h.2 s' (by omega) hlt (by omega) hcop

private lemma checkPrimRLoop_sound (cMax : ℕ) :
    ∀ fuel r0 : ℕ, checkPrimRLoop cMax fuel r0 = true →
      ∀ r : ℕ, r0 ≤ r → r < r0 + fuel → r * r / 2 ≤ cMax →
      checkPrimS0Loop cMax r r 1 = true := by
  intro fuel
  induction fuel with
  | zero => intro r0 _ r h1 h2 _; omega
  | succ f ih =>
    intro r0 h r h1 h2 hcle
    unfold checkPrimRLoop at h
    have hnot : ¬ (cMax < r0 * r0 / 2) := by
      have : r0 * r0 ≤ r * r := Nat.mul_le_mul h1 h1
      omega
    rw [ite_eq_right hnot, Bool.and_eq_true] at h
    by_cases heq : r = r0
    · subst heq; exact h.1
    · exact ih (r0 + 1) h.2 r (by omega) (by omega) hcle

theorem prim_small_c_elim {U V c K z s : ℕ}
    (hp : PythPrim U V c) (hz3 : 3 ≤ z) (hz18 : z ≤ 18) (hKz : z < K) (hs1 : 1 ≤ s)
    (hc : c ≤ 7168) (heq : U ^ K + V ^ s = c ^ z) : False := by
  have ⟨hU3, hV3, _, _, _, hVc⟩ := pyth_bounds hp
  obtain ⟨g, r, s0, hg, hs01, hs0r, hcop_rs, hadd, hsub, hU⟩ := pyth_param hp
  have hr_ge2 : 2 ≤ r := by omega
  have hrr_le : r * r / 2 ≤ 7168 := by
    have : g * r ^ 2 < 2 * c := by omega
    rcases hg with rfl | rfl <;> (rw [← sq]; omega)
  have hr_le : r < 122 := by
    by_contra hge; push Not at hge
    have : 122 * 122 ≤ r * r := Nat.mul_le_mul hge hge
    omega
  have hrow := checkPrimRLoop_sound 7168 120 2 checkPrimSmallC_true r hr_ge2 hr_le hrr_le
  have hpair := checkPrimS0Loop_sound 7168 r r 1 hrow s0 hs01 hs0r (by omega) hcop_rs
  rcases hg with rfl | rfl
  · have hpar : (r + s0) % 2 = 0 := by
      have hsq : (r ^ 2 + s0 ^ 2) % 2 = 0 := by
        have h2c' : r ^ 2 + s0 ^ 2 = 2 * c := by omega
        omega
      have hr2 : r ^ 2 % 2 = r % 2 := by rw [sq, Nat.mul_mod]; have := Nat.mod_lt r (by omega : 0 < 2); interval_cases r % 2 <;> norm_num
      have hs2 : s0 ^ 2 % 2 = s0 % 2 := by rw [sq, Nat.mul_mod]; have := Nat.mod_lt s0 (by omega : 0 < 2); interval_cases s0 % 2 <;> norm_num
      omega
    have hc_eq : (r * r + s0 * s0) / 2 = c := by rw [← sq, ← sq]; omega
    have hV_eq : (r * r - s0 * s0) / 2 = V := by rw [← sq, ← sq]; omega
    have hU_eq : r * s0 = U := by linarith only [hU]
    have hchk := (hpair.1 hpar (by rw [hc_eq]; exact hc)).1
    rw [hU_eq, hV_eq, hc_eq] at hchk
    exact checkPrimTriple_sound (by omega) (by omega) hc hz3 hz18 (by omega) hs1 hchk heq
  · have hc_eq : r * r + s0 * s0 = c := by rw [← sq, ← sq]; omega
    have hV_eq : r * r - s0 * s0 = V := by rw [← sq, ← sq]; omega
    have hU_eq : 2 * r * s0 = U := by linarith only [hU]
    have hchk := (hpair.2 (by rw [hc_eq]; exact hc)).1
    rw [hU_eq, hV_eq, hc_eq] at hchk
    exact checkPrimTriple_sound (by omega) (by omega) hc hz3 hz18 (by omega) hs1 hchk heq

/-! ## 4. Small-`c` scaled box scanner (`c ≤ 3750`, `5 ≤ z ≤ 17`) -/

private def checkScaledOneV1 (U V c z s V1 : ℕ) : Bool :=
  if V1 < 2 || V % V1 != 0 then true
  else
    let V2 := V / V1
    if Nat.gcd V1 V2 != 1 then true
    else
      let n := floorRoot (V1 ^ s) (z - s)
      if n < 2 || n ^ (z - s) != V1 ^ s then true
      else
        let rem := c ^ z - V2 ^ s
        let cur := U ^ (z + 1) * n
        checkHasPow (U * n) cur rem 240

private def checkScaledDivs (U V c z s : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d * d > V then true
    else
      let ok := if V % d == 0 then checkScaledOneV1 U V c z s d && checkScaledOneV1 U V c z s (V / d) else true
      ok && checkScaledDivs U V c z s fuel (d + 1)

private lemma checkScaledDivs_sound {U V c z s V1 : ℕ}
    (hV_pos : 0 < V) (hV1_pos : 1 ≤ V1) (hV1_dvd : V1 ∣ V) (hV_le : V ≤ 3750)
    (hok : checkScaledDivs U V c z s 62 1 = true) :
    checkScaledOneV1 U V c z s V1 = true := by
  obtain ⟨V2, hVeq⟩ := hV1_dvd
  have hstep : ∀ fuel a : ℕ, a + fuel = 63 → checkScaledDivs U V c z s fuel a = true →
      ∀ d : ℕ, a ≤ d → d * d ≤ V → V % d = 0 →
        checkScaledOneV1 U V c z s d = true ∧ checkScaledOneV1 U V c z s (V / d) = true := by
    intro fuel
    induction fuel with
    | zero =>
      intro a ha _ d had hsq _
      have : 63 ≤ d := by omega
      nlinarith only [this, hsq, hV_le]
    | succ f ih =>
      intro a ha haux d had hsq hmod
      unfold checkScaledDivs at haux
      by_cases hgt : a * a > V
      · nlinarith only [had, hsq, hgt]
      rw [ite_eq_right hgt, Bool.and_eq_true] at haux
      by_cases heq : d = a
      · subst heq
        have hp := haux.1
        rw [ite_eq_left (by simp [hmod]), Bool.and_eq_true] at hp
        exact hp
      · exact ih (a + 1) (by omega) haux.2 d (by omega) hsq hmod
  by_cases hle : V1 ≤ V2
  · have hsq : V1 * V1 ≤ V := by rw [hVeq]; exact Nat.mul_le_mul_left V1 hle
    exact (hstep 62 1 (by omega) hok V1 hV1_pos hsq (Nat.mod_eq_zero_of_dvd ⟨V2, hVeq⟩)).1
  · push Not at hle
    have hV2_pos : 1 ≤ V2 := by
      rcases Nat.eq_zero_or_pos V2 with rfl | h
      · simp at hVeq; omega
      · exact h
    have hsq : V2 * V2 ≤ V := by rw [hVeq]; exact Nat.mul_le_mul_right V2 hle.le
    have hmod : V % V2 = 0 := Nat.mod_eq_zero_of_dvd ⟨V1, by rw [hVeq, mul_comm]⟩
    have hdiv : V / V2 = V1 := by rw [hVeq, mul_comm, Nat.mul_div_cancel_left _ (by omega)]
    rw [← hdiv]
    exact (hstep 62 1 (by omega) hok V2 hV2_pos hsq hmod).2

private def checkScaledTripleGoS (U V c z : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, s =>
    if z ≤ s then true
    else checkScaledDivs U V c z s 62 1 && checkScaledTripleGoS U V c z fuel (s + 1)

private def checkScaledTripleZ (U V c z : ℕ) : Bool :=
  checkScaledTripleGoS U V c z (z - 1) 1

private def checkScaledTripleGoZ (U V c : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, z => checkScaledTripleZ U V c z && checkScaledTripleGoZ U V c fuel (z + 1)

private def checkScaledTriple (U V c : ℕ) : Bool :=
  checkScaledTripleGoZ U V c 13 5

private def checkScaledS0Loop (cMax r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, s0 =>
    if r ≤ s0 then true
    else
      let ok :=
        if Nat.gcd r s0 != 1 then true
        else
          let ok1 :=
            if (r + s0) % 2 == 0 then
              let c := (r * r + s0 * s0) / 2
              if c ≤ cMax then
                let u := r * s0
                let v := (r * r - s0 * s0) / 2
                checkScaledTriple u v c && checkScaledTriple v u c
              else true
            else true
          let c2 := r * r + s0 * s0
          let ok2 :=
            if c2 ≤ cMax then
              let u2 := 2 * r * s0
              let v2 := r * r - s0 * s0
              checkScaledTriple u2 v2 c2 && checkScaledTriple v2 u2 c2
            else true
          ok1 && ok2
      ok && checkScaledS0Loop cMax r fuel (s0 + 1)

private def checkScaledRLoop (cMax : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, r =>
    if cMax < r * r / 2 then true
    else checkScaledS0Loop cMax r r 1 && checkScaledRLoop cMax fuel (r + 1)

theorem checkScaledSmallC_true : checkScaledRLoop 3750 87 2 = true := by native_decide

private lemma checkScaledTriple_sound {a b c n K z s U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n) (hr : ScaledReduced a b c n K z s U V1 V2)
    (hz5 : 5 ≤ z) (hz17 : z ≤ 17) (hc : c ≤ 3750)
    (hok : checkScaledTriple U (V1 * V2) c = true) : False := by
  have ⟨ha3, hb3, _, _, hac, hbc⟩ := pyth_bounds hp
  have hU3 : 3 ≤ U := by rcases hr.uv_perm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hV_lt_c : V1 * V2 < c := by rcases hr.uv_perm with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> assumption
  have hV_pos : 0 < V1 * V2 := mul_pos (by have := hr.hV1_gt; omega) hr.hV2_pos
  have hgoZ : ∀ fuel z0 : ℕ, checkScaledTripleGoZ U (V1 * V2) c fuel z0 = true →
      ∀ z' : ℕ, z0 ≤ z' → z' < z0 + fuel → checkScaledTripleZ U (V1 * V2) c z' = true := by
    intro fuel
    induction fuel with
    | zero => intro z0 _ z' h1 h2; omega
    | succ f ih =>
      intro z0 h z' h1 h2
      unfold checkScaledTripleGoZ at h
      rw [Bool.and_eq_true] at h
      by_cases heq : z' = z0
      · subst heq; exact h.1
      · exact ih (z0 + 1) h.2 z' (by omega) (by omega)
  have htz := hgoZ 13 5 hok z hz5 (by omega)
  have hgoS : ∀ fuel s0 : ℕ, checkScaledTripleGoS U (V1 * V2) c z fuel s0 = true →
      ∀ s' : ℕ, s0 ≤ s' → s' < z → s' < s0 + fuel → checkScaledDivs U (V1 * V2) c z s' 62 1 = true := by
    intro fuel
    induction fuel with
    | zero => intro s0 _ s' h1 _ h2; omega
    | succ f ih =>
      intro s0 h s' h1 hlt h2
      unfold checkScaledTripleGoS at h
      have hnot : ¬ (z ≤ s0) := by omega
      rw [ite_eq_right hnot, Bool.and_eq_true] at h
      by_cases heq : s' = s0
      · subst heq; exact h.1
      · exact ih (s0 + 1) h.2 s' (by omega) hlt (by omega)
  have hdiv := hgoS (z - 1) 1 htz s hr.hs_pos hr.hs_lt_z (by have := hr.hs_lt_z; omega)
  have hone := checkScaledDivs_sound hV_pos (by have := hr.hV1_gt; omega) ⟨V2, rfl⟩ (by omega) hdiv
  unfold checkScaledOneV1 at hone
  have hmod : (V1 * V2) % V1 = 0 := Nat.mod_eq_zero_of_dvd ⟨V2, rfl⟩
  have hdiv_v : (V1 * V2) / V1 = V2 := Nat.mul_div_cancel_left V2 (by have := hr.hV1_gt; omega)
  have hcond1 : (decide (V1 < 2) || ((V1 * V2) % V1 != 0)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
    exact ⟨by have := hr.hV1_gt; omega, hmod⟩
  dsimp only at hone
  rw [ite_eq_right (by rw [hcond1]; decide)] at hone
  simp only [hdiv_v, hr.cop_V1_V2.gcd_eq_one] at hone
  rw [ite_eq_right (by decide)] at hone
  have hV1s_lt : V1 ^ s < 2 ^ 260 := by
    calc V1 ^ s ≤ 3750 ^ s := Nat.pow_le_pow_left (by
          have := Nat.le_mul_of_pos_right V1 hr.hV2_pos; omega) s
      _ ≤ 3750 ^ 17 := Nat.pow_le_pow_right (by norm_num) (by have := hr.hs_lt_z; omega)
      _ < 2 ^ 260 := by norm_num
  have hn_root : floorRoot (V1 ^ s) (z - s) = n :=
    floorRoot_eq_of_pow (by have := hr.hs_lt_z; omega) hV1s_lt hr.hV1_eq.symm
  simp only [hn_root] at hone
  have hcond2 : (decide (n < 2) || (n ^ (z - s) != V1 ^ s)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
    exact ⟨by omega, hr.hV1_eq.symm⟩
  rw [ite_eq_right (by rw [hcond2]; decide)] at hone
  have hcz_lt : c ^ z < 2 ^ 240 := by
    calc c ^ z ≤ 3750 ^ z := Nat.pow_le_pow_left hc z
      _ ≤ 3750 ^ 17 := Nat.pow_le_pow_right (by norm_num) hz17
      _ < 2 ^ 240 := by norm_num
  have hcur_pos : 1 ≤ U ^ (z + 1) * n :=
    Nat.succ_le_of_lt (mul_pos (pow_pos (by omega : 0 < U) (z + 1)) (by omega : 0 < n))
  have hrem_lt : c ^ z - V2 ^ s < (U ^ (z + 1) * n) * 2 ^ 240 := by
    calc c ^ z - V2 ^ s ≤ c ^ z := Nat.sub_le _ _
      _ < 2 ^ 240 := hcz_lt
      _ = 1 * 2 ^ 240 := (one_mul _).symm
      _ ≤ (U ^ (z + 1) * n) * 2 ^ 240 := Nat.mul_le_mul_right _ hcur_pos
  have hno := checkHasPow_sound_log (U * n) (c ^ z - V2 ^ s) (by nlinarith) 240 (U ^ (z + 1) * n)
    hcur_pos hrem_lt hone (K - (z + 1))
  have hpow_eq : U ^ (z + 1) * n * (U * n) ^ (K - (z + 1)) = U ^ K * n ^ (K - z) := by
    rw [mul_pow]
    calc U ^ (z + 1) * n * (U ^ (K - (z + 1)) * n ^ (K - (z + 1)))
        = (U ^ (z + 1) * U ^ (K - (z + 1))) * (n * n ^ (K - (z + 1))) := by ring
      _ = U ^ K * n ^ (K - z) := by
          rw [← pow_add, ← pow_succ', show z + 1 + (K - (z + 1)) = K by have := hr.hz_lt_K; omega,
            show K - (z + 1) + 1 = K - z by have := hr.hz_lt_K; omega]
  rw [hpow_eq] at hno
  exact hno (by have := hr.heq; omega)

private lemma checkScaledS0Loop_sound (cMax r : ℕ) :
    ∀ fuel s0 : ℕ, checkScaledS0Loop cMax r fuel s0 = true →
      ∀ s' : ℕ, s0 ≤ s' → s' < r → s' < s0 + fuel → r.Coprime s' →
      ((r + s') % 2 = 0 → (r * r + s' * s') / 2 ≤ cMax →
        checkScaledTriple (r * s') ((r * r - s' * s') / 2) ((r * r + s' * s') / 2) = true ∧
        checkScaledTriple ((r * r - s' * s') / 2) (r * s') ((r * r + s' * s') / 2) = true) ∧
      (r * r + s' * s' ≤ cMax →
        checkScaledTriple (2 * r * s') (r * r - s' * s') (r * r + s' * s') = true ∧
        checkScaledTriple (r * r - s' * s') (2 * r * s') (r * r + s' * s') = true) := by
  intro fuel
  induction fuel with
  | zero => intro s0 _ s' h1 _ h2 _; omega
  | succ f ih =>
    intro s0 h s' h1 hlt h2 hcop
    unfold checkScaledS0Loop at h
    have hnot : ¬ (r ≤ s0) := by omega
    rw [ite_eq_right hnot, Bool.and_eq_true] at h
    by_cases heq : s' = s0
    · subst heq
      have hok := h.1
      rw [ite_eq_right (by simp [hcop.gcd_eq_one]), Bool.and_eq_true] at hok
      constructor
      · intro hpar hcle
        have h1' := hok.1
        rw [ite_eq_left (by simp [hpar]), ite_eq_left hcle, Bool.and_eq_true] at h1'
        exact h1'
      · intro hcle
        have h2' := hok.2
        rw [ite_eq_left hcle, Bool.and_eq_true] at h2'
        exact h2'
    · exact ih (s0 + 1) h.2 s' (by omega) hlt (by omega) hcop

private lemma checkScaledRLoop_sound (cMax : ℕ) :
    ∀ fuel r0 : ℕ, checkScaledRLoop cMax fuel r0 = true →
      ∀ r : ℕ, r0 ≤ r → r < r0 + fuel → r * r / 2 ≤ cMax →
      checkScaledS0Loop cMax r r 1 = true := by
  intro fuel
  induction fuel with
  | zero => intro r0 _ r h1 h2 _; omega
  | succ f ih =>
    intro r0 h r h1 h2 hcle
    unfold checkScaledRLoop at h
    have hnot : ¬ (cMax < r0 * r0 / 2) := by
      have : r0 * r0 ≤ r * r := Nat.mul_le_mul h1 h1
      omega
    rw [ite_eq_right hnot, Bool.and_eq_true] at h
    by_cases heq : r = r0
    · subst heq; exact h.1
    · exact ih (r0 + 1) h.2 r (by omega) (by omega) hcle

theorem scaled_small_c_elim {a b c n K z s U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n) (hr : ScaledReduced a b c n K z s U V1 V2)
    (hz5 : 5 ≤ z) (hz17 : z ≤ 17) (hc : c ≤ 3750) : False := by
  have hprimUV : PythPrim U (V1 * V2) c := by
    rcases hr.uv_perm with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [h]; exact hp
    · rw [h]; exact ⟨hp.2.1, hp.1, hp.2.2.1, hp.2.2.2.1.symm, by linarith [hp.2.2.2.2]⟩
  obtain ⟨g, r, s0, hg, hs01, hs0r, hcop_rs, hadd, hsub, hU⟩ := pyth_param hprimUV
  have hrr_le : r * r / 2 ≤ 3750 := by
    have ⟨_, _, _, _, _, hVc⟩ := pyth_bounds hprimUV
    rcases hg with rfl | rfl <;> (rw [← sq]; omega)
  have hr_le : r < 89 := by
    by_contra hge; push Not at hge
    have : 89 * 89 ≤ r * r := Nat.mul_le_mul hge hge
    omega
  have hrow := checkScaledRLoop_sound 3750 87 2 checkScaledSmallC_true r (by omega) hr_le hrr_le
  have hpair := checkScaledS0Loop_sound 3750 r r 1 hrow s0 hs01 hs0r (by omega) hcop_rs
  have ⟨_, _, _, _, _, hVc⟩ := pyth_bounds hprimUV
  rcases hg with rfl | rfl
  · have hpar : (r + s0) % 2 = 0 := by
      have hsq : (r ^ 2 + s0 ^ 2) % 2 = 0 := by
        have h2c' : r ^ 2 + s0 ^ 2 = 2 * c := by omega
        omega
      have hr2 : r ^ 2 % 2 = r % 2 := by rw [sq, Nat.mul_mod]; have := Nat.mod_lt r (by omega : 0 < 2); interval_cases r % 2 <;> norm_num
      have hs2 : s0 ^ 2 % 2 = s0 % 2 := by rw [sq, Nat.mul_mod]; have := Nat.mod_lt s0 (by omega : 0 < 2); interval_cases s0 % 2 <;> norm_num
      omega
    have hc_eq : (r * r + s0 * s0) / 2 = c := by rw [← sq, ← sq]; omega
    have hV_eq : (r * r - s0 * s0) / 2 = V1 * V2 := by rw [← sq, ← sq]; omega
    have hU_eq : r * s0 = U := by linarith only [hU]
    have hchk := (hpair.1 hpar (by rw [hc_eq]; exact hc)).1
    rw [hU_eq, hV_eq, hc_eq] at hchk
    exact checkScaledTriple_sound hp hn hr hz5 hz17 hc hchk
  · have hc_eq : r * r + s0 * s0 = c := by rw [← sq, ← sq]; omega
    have hV_eq : r * r - s0 * s0 = V1 * V2 := by rw [← sq, ← sq]; omega
    have hU_eq : 2 * r * s0 = U := by linarith only [hU]
    have hchk := (hpair.2 (by rw [hc_eq]; exact hc)).1
    rw [hU_eq, hV_eq, hc_eq] at hchk
    exact checkScaledTriple_sound hp hn hr hz5 hz17 hc hchk

/-! ## 5. Exact floor scanner for `(9, 8, 4)` and `(7, 6, 4)` -/

private def checkFloorOne (z s U V c : ℕ) : Bool :=
  let UK := U ^ (z + 1)
  let cz := c ^ z
  let n := cz / UK
  let rem := cz % UK
  if n < 2 || n > V * V then true
  else
    let V1 := floorRoot (n ^ (z - s)) s
    if V1 ^ s != n ^ (z - s) || V % V1 != 0 then true
    else
      let V2 := V / V1
      if Nat.gcd V1 V2 != 1 then true
      else rem != V2 ^ s

private def checkFloorS0Loop (z s cMax r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, s0 =>
    if r ≤ s0 then true
    else
      let ok :=
        if Nat.gcd r s0 != 1 then true
        else
          let ok1 :=
            if (r + s0) % 2 == 0 then
              let c := (r * r + s0 * s0) / 2
              if c ≤ cMax then
                let u := r * s0
                let v := (r * r - s0 * s0) / 2
                checkFloorOne z s u v c && checkFloorOne z s v u c
              else true
            else true
          let c2 := r * r + s0 * s0
          let ok2 :=
            if c2 ≤ cMax then
              let u2 := 2 * r * s0
              let v2 := r * r - s0 * s0
              checkFloorOne z s u2 v2 c2 && checkFloorOne z s v2 u2 c2
            else true
          ok1 && ok2
      ok && checkFloorS0Loop z s cMax r fuel (s0 + 1)

private def checkFloorRLoop (z s cMax : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, r =>
    if cMax < r * r / 2 then true
    else checkFloorS0Loop z s cMax r r 1 && checkFloorRLoop z s cMax fuel (r + 1)

theorem checkFloor_984_true : checkFloorRLoop 8 4 700000 1184 2 = true := by native_decide
theorem checkFloor_764_true : checkFloorRLoop 6 4 200000 633 2 = true := by native_decide

private lemma checkFloorS0Loop_sound (z s cMax r : ℕ) :
    ∀ fuel s0 : ℕ, checkFloorS0Loop z s cMax r fuel s0 = true →
      ∀ s' : ℕ, s0 ≤ s' → s' < r → s' < s0 + fuel → r.Coprime s' →
      ((r + s') % 2 = 0 → (r * r + s' * s') / 2 ≤ cMax →
        checkFloorOne z s (r * s') ((r * r - s' * s') / 2) ((r * r + s' * s') / 2) = true) ∧
      (r * r + s' * s' ≤ cMax →
        checkFloorOne z s (2 * r * s') (r * r - s' * s') (r * r + s' * s') = true) := by
  intro fuel
  induction fuel with
  | zero => intro s0 _ s' h1 _ h2 _; omega
  | succ f ih =>
    intro s0 h s' h1 hlt h2 hcop
    unfold checkFloorS0Loop at h
    rw [ite_eq_right (by omega : ¬ (r ≤ s0)), Bool.and_eq_true] at h
    by_cases heq : s' = s0
    · subst heq
      have hok := h.1
      rw [ite_eq_right (by simp [hcop.gcd_eq_one]), Bool.and_eq_true] at hok
      constructor
      · intro hpar hcle
        have h1' := hok.1
        rw [ite_eq_left (by simp [hpar]), ite_eq_left hcle, Bool.and_eq_true] at h1'
        exact h1'.1
      · intro hcle
        have h2' := hok.2
        rw [ite_eq_left hcle, Bool.and_eq_true] at h2'
        exact h2'.1
    · exact ih (s0 + 1) h.2 s' (by omega) hlt (by omega) hcop

private lemma checkFloorRLoop_sound (z s cMax : ℕ) :
    ∀ fuel r0 : ℕ, checkFloorRLoop z s cMax fuel r0 = true →
      ∀ r : ℕ, r0 ≤ r → r < r0 + fuel → r * r / 2 ≤ cMax →
      checkFloorS0Loop z s cMax r r 1 = true := by
  intro fuel
  induction fuel with
  | zero => intro r0 _ r h1 h2 _; omega
  | succ f ih =>
    intro r0 h r h1 h2 hcle
    unfold checkFloorRLoop at h
    have hnot : ¬ (cMax < r0 * r0 / 2) := by have := Nat.mul_le_mul h1 h1; omega
    rw [ite_eq_right hnot, Bool.and_eq_true] at h
    by_cases heq : r = r0
    · subst heq; exact h.1
    · exact ih (r0 + 1) h.2 r (by omega) (by omega) hcle

private lemma checkFloorOne_elim {a b c n z s U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n) (hr : ScaledReduced a b c n (z + 1) z s U V1 V2)
    (hV2_lt_UK : V2 ^ s < U ^ (z + 1)) (hn_le : n ≤ (V1 * V2) ^ 2)
    (hn_pow_lt : n ^ (z - s) < 2 ^ 260)
    (hok : checkFloorOne z s U (V1 * V2) c = true) : False := by
  have hU_pos : 0 < U := by rcases hr.uv_perm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hp.1; exact hp.2.1]
  have hheq : U ^ (z + 1) * n + V2 ^ s = c ^ z := by simpa using hr.heq
  have hdiv : c ^ z / U ^ (z + 1) = n := by
    rw [← hheq, add_comm, Nat.add_mul_div_left _ _ (pow_pos hU_pos _), Nat.div_eq_of_lt hV2_lt_UK, zero_add]
  have hrem : c ^ z % U ^ (z + 1) = V2 ^ s := by
    rw [← hheq, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hV2_lt_UK]
  unfold checkFloorOne at hok
  simp only [hdiv, hrem] at hok
  have hcond1 : (decide (n < 2) || decide (n > V1 * V2 * (V1 * V2))) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨by omega, by rw [← sq]; omega⟩
  rw [ite_eq_right (by rw [hcond1]; decide)] at hok
  have hV1_root : floorRoot (n ^ (z - s)) s = V1 :=
    floorRoot_eq_of_pow hr.hs_pos hn_pow_lt hr.hV1_eq
  simp only [hV1_root] at hok
  have hcond2 : (V1 ^ s != n ^ (z - s) || (V1 * V2) % V1 != 0) = false := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq]
    exact ⟨hr.hV1_eq, Nat.mod_eq_zero_of_dvd ⟨V2, rfl⟩⟩
  rw [ite_eq_right (by rw [hcond2]; decide)] at hok
  have hV2_eq : (V1 * V2) / V1 = V2 := Nat.mul_div_cancel_left V2 (by have := hr.hV1_gt; omega)
  simp only [hV2_eq, hr.cop_V1_V2.gcd_eq_one] at hok
  rw [ite_eq_right (by decide)] at hok
  simp only [bne_iff_ne, ne_eq] at hok
  exact hok trivial

theorem scaled_floor_elim {a b c n K z s U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n) (hr : ScaledReduced a b c n K z s U V1 V2)
    (hcase : (K = 9 ∧ z = 8 ∧ s = 4 ∧ c ≤ 700000) ∨ (K = 7 ∧ z = 6 ∧ s = 4 ∧ c ≤ 200000)) : False := by
  have hprimUV : PythPrim U (V1 * V2) c := by
    rcases hr.uv_perm with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [h]; exact hp
    · rw [h]; exact ⟨hp.2.1, hp.1, hp.2.2.1, hp.2.2.2.1.symm, by linarith [hp.2.2.2.2]⟩
  have ⟨hU3, _, hc5, _, _, hVc⟩ := pyth_bounds hprimUV
  obtain ⟨g, r, s0, hg, hs01, hs0r, hcop_rs, hadd, hsub, hU⟩ := pyth_param hprimUV
  have hV2_lt_c : V1 * V2 < c := hVc
  have hV2_lt : V2 < c := lt_of_le_of_lt (Nat.le_mul_of_pos_left V2 (by have := hr.hV1_gt; omega)) hVc
  rcases hcase with ⟨rfl, rfl, rfl, hc⟩ | ⟨rfl, rfl, rfl, hc⟩
  · -- (9, 8, 4): V1^4 = n^4 => n = V1
    have hn_eq : n = V1 := (Nat.pow_left_inj (by norm_num : 4 ≠ 0)).mp (by simpa using hr.hV1_eq.symm)
    have hV2_lt_U9 : V2 ^ 4 < U ^ 9 := by
      have hheq : U ^ 9 * n + V2 ^ 4 = c ^ 8 := by simpa using hr.heq
      have h5V : 5 * V2 ^ 4 ≤ c ^ 8 := by
        calc 5 * V2 ^ 4 ≤ c * c ^ 4 := Nat.mul_le_mul hc5 (Nat.pow_le_pow_left hV2_lt.le 4)
          _ = c ^ 5 := by ring
          _ ≤ c ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h4c : 4 * c ^ 8 ≤ 5 * (U ^ 9 * n) := by omega
      have hn_lt_c : n < c := by rw [hn_eq]; exact lt_of_le_of_lt (Nat.le_mul_of_pos_right V1 hr.hV2_pos) hVc
      have h5U : 4 * c ^ 7 < 5 * U ^ 9 := by
        have hlt : 4 * c ^ 8 < 5 * (U ^ 9 * c) :=
          lt_of_le_of_lt h4c (Nat.mul_lt_mul_of_pos_left
            (Nat.mul_lt_mul_of_pos_left hn_lt_c (pow_pos (by omega) 9)) (by norm_num))
        have hmul : c * (4 * c ^ 7) < c * (5 * U ^ 9) := by
          rw [show c * (4 * c ^ 7) = 4 * c ^ 8 by ring, show c * (5 * U ^ 9) = 5 * (U ^ 9 * c) by ring]
          exact hlt
        exact lt_of_mul_lt_mul_left hmul (Nat.zero_le c)
      have hc4_lt : 5 * c ^ 4 ≤ 4 * c ^ 7 := by
        have : 5 ≤ 4 * c ^ 3 := by
          have : 125 ≤ c ^ 3 := by
            calc 125 = 5 ^ 3 := by norm_num
              _ ≤ c ^ 3 := Nat.pow_le_pow_left hc5 3
          omega
        calc 5 * c ^ 4 ≤ 4 * c ^ 3 * c ^ 4 := Nat.mul_le_mul_right _ this
          _ = 4 * c ^ 7 := by ring
      have hV4_le : V2 ^ 4 ≤ c ^ 4 := Nat.pow_le_pow_left hV2_lt.le 4
      nlinarith only [h5U, hc4_lt, hV4_le]
    have hn_le : n ≤ (V1 * V2) ^ 2 := by
      rw [hn_eq]
      calc V1 ≤ V1 * V2 := Nat.le_mul_of_pos_right V1 hr.hV2_pos
        _ ≤ (V1 * V2) ^ 2 := Nat.le_self_pow (by norm_num) _
    have hpow_lt : n ^ (8 - 4) < 2 ^ 260 := by
      have : n < 700000 := by
        rw [hn_eq]; exact lt_of_le_of_lt (Nat.le_mul_of_pos_right V1 hr.hV2_pos) (hVc.trans_le hc)
      calc n ^ 4 ≤ 700000 ^ 4 := Nat.pow_le_pow_left this.le 4
        _ < 2 ^ 260 := by norm_num
    have hrr_le : r * r / 2 ≤ 700000 := by rcases hg with rfl | rfl <;> (rw [← sq]; omega)
    have hr_le : r < 1186 := by
      by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega
    have hrow := checkFloorRLoop_sound 8 4 700000 1184 2 checkFloor_984_true r (by omega) hr_le hrr_le
    have hpair := checkFloorS0Loop_sound 8 4 700000 r r 1 hrow s0 hs01 hs0r (by omega) hcop_rs
    rcases hg with rfl | rfl
    · have hpar : (r + s0) % 2 = 0 := by
        have hsq : (r ^ 2 + s0 ^ 2) % 2 = 0 := by
          have h2c' : r ^ 2 + s0 ^ 2 = 2 * c := by omega
          omega
        have hr2 : r ^ 2 % 2 = r % 2 := by rw [sq, Nat.mul_mod]; have := Nat.mod_lt r (by omega : 0 < 2); interval_cases r % 2 <;> norm_num
        have hs2 : s0 ^ 2 % 2 = s0 % 2 := by rw [sq, Nat.mul_mod]; have := Nat.mod_lt s0 (by omega : 0 < 2); interval_cases s0 % 2 <;> norm_num
        omega
      have hc_eq : (r * r + s0 * s0) / 2 = c := by rw [← sq, ← sq]; omega
      have hV_eq : (r * r - s0 * s0) / 2 = V1 * V2 := by rw [← sq, ← sq]; omega
      have hU_eq : r * s0 = U := by linarith only [hU]
      have hchk := hpair.1 hpar (by rw [hc_eq]; exact hc)
      rw [hU_eq, hV_eq, hc_eq] at hchk
      exact checkFloorOne_elim hp hn hr hV2_lt_U9 hn_le hpow_lt hchk
    · have hc_eq : r * r + s0 * s0 = c := by rw [← sq, ← sq]; omega
      have hV_eq : r * r - s0 * s0 = V1 * V2 := by rw [← sq, ← sq]; omega
      have hU_eq : 2 * r * s0 = U := by linarith only [hU]
      have hchk := hpair.2 (by rw [hc_eq]; exact hc)
      rw [hU_eq, hV_eq, hc_eq] at hchk
      exact checkFloorOne_elim hp hn hr hV2_lt_U9 hn_le hpow_lt hchk
  · -- (7, 6, 4): V1^4 = n^2 => n = V1^2
    have hn_eq : n = V1 ^ 2 := (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp (by
      have : (V1 ^ 2) ^ 2 = n ^ 2 := by rw [← pow_mul]; simpa using hr.hV1_eq
      exact this.symm)
    have hV2_lt_U7 : V2 ^ 4 < U ^ 7 := by
      by_cases hV2_1 : V2 = 1
      · subst hV2_1
        simp only [one_pow]
        calc 1 < 3 ^ 7 := by norm_num
          _ ≤ U ^ 7 := Nat.pow_le_pow_left hU3 7
      · have hV2_2 : 2 ≤ V2 := by have := hr.hV2_pos; omega
        have hheq : U ^ 7 * n + V2 ^ 4 = c ^ 6 := by simpa using hr.heq
        have h5V : 5 * V2 ^ 4 ≤ c ^ 6 := by
          calc 5 * V2 ^ 4 ≤ c * c ^ 4 := Nat.mul_le_mul hc5 (Nat.pow_le_pow_left hV2_lt.le 4)
            _ = c ^ 5 := by ring
            _ ≤ c ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
        have h4c : 4 * c ^ 6 ≤ 5 * (U ^ 7 * n) := by omega
        have h4n : 4 * n < c ^ 2 := by
          rw [hn_eq]
          calc 4 * V1 ^ 2 ≤ V2 ^ 2 * V1 ^ 2 := Nat.mul_le_mul_right _ (by nlinarith only [hV2_2])
            _ = (V1 * V2) ^ 2 := by ring
            _ < c ^ 2 := Nat.pow_lt_pow_left hVc (by norm_num)
        have hU7_gt : c ^ 4 < U ^ 7 := by
          have : 5 * U ^ 7 * (4 * n) < 5 * U ^ 7 * c ^ 2 :=
            Nat.mul_lt_mul_of_pos_left h4n (mul_pos (by norm_num) (pow_pos (by omega) 7))
          have h16 : 16 * c ^ 6 ≤ 5 * U ^ 7 * (4 * n) := by
            calc 16 * c ^ 6 = 4 * (4 * c ^ 6) := by ring
              _ ≤ 4 * (5 * (U ^ 7 * n)) := Nat.mul_le_mul_left 4 h4c
              _ = 5 * U ^ 7 * (4 * n) := by ring
          have : 16 * c ^ 6 < 5 * U ^ 7 * c ^ 2 := lt_of_le_of_lt h16 this
          have : 16 * c ^ 4 < 5 * U ^ 7 := by
            have h1 : c ^ 2 * (16 * c ^ 4) < c ^ 2 * (5 * U ^ 7) := by
              have e1 : c ^ 2 * (16 * c ^ 4) = 16 * c ^ 6 := by ring
              have e2 : c ^ 2 * (5 * U ^ 7) = 5 * U ^ 7 * c ^ 2 := by ring
              omega
            exact lt_of_mul_lt_mul_left h1 (Nat.zero_le _)
          omega
        exact lt_of_le_of_lt (Nat.pow_le_pow_left hV2_lt.le 4) hU7_gt
    have hn_le : n ≤ (V1 * V2) ^ 2 := by
      rw [hn_eq]; exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right V1 hr.hV2_pos) 2
    have hpow_lt : n ^ (6 - 4) < 2 ^ 260 := by
      have : V1 < 200000 := lt_of_le_of_lt (Nat.le_mul_of_pos_right V1 hr.hV2_pos) (hVc.trans_le hc)
      rw [hn_eq, ← pow_mul]
      calc V1 ^ 4 ≤ 200000 ^ 4 := Nat.pow_le_pow_left this.le 4
        _ < 2 ^ 260 := by norm_num
    have hrr_le : r * r / 2 ≤ 200000 := by rcases hg with rfl | rfl <;> (rw [← sq]; omega)
    have hr_le : r < 635 := by
      by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega
    have hrow := checkFloorRLoop_sound 6 4 200000 633 2 checkFloor_764_true r (by omega) hr_le hrr_le
    have hpair := checkFloorS0Loop_sound 6 4 200000 r r 1 hrow s0 hs01 hs0r (by omega) hcop_rs
    rcases hg with rfl | rfl
    · have hpar : (r + s0) % 2 = 0 := by
        have hsq : (r ^ 2 + s0 ^ 2) % 2 = 0 := by
          have h2c' : r ^ 2 + s0 ^ 2 = 2 * c := by omega
          omega
        have hr2 : r ^ 2 % 2 = r % 2 := by rw [sq, Nat.mul_mod]; have := Nat.mod_lt r (by omega : 0 < 2); interval_cases r % 2 <;> norm_num
        have hs2 : s0 ^ 2 % 2 = s0 % 2 := by rw [sq, Nat.mul_mod]; have := Nat.mod_lt s0 (by omega : 0 < 2); interval_cases s0 % 2 <;> norm_num
        omega
      have hc_eq : (r * r + s0 * s0) / 2 = c := by rw [← sq, ← sq]; omega
      have hV_eq : (r * r - s0 * s0) / 2 = V1 * V2 := by rw [← sq, ← sq]; omega
      have hU_eq : r * s0 = U := by linarith only [hU]
      have hchk := hpair.1 hpar (by rw [hc_eq]; exact hc)
      rw [hU_eq, hV_eq, hc_eq] at hchk
      exact checkFloorOne_elim hp hn hr hV2_lt_U7 hn_le hpow_lt hchk
    · have hc_eq : r * r + s0 * s0 = c := by rw [← sq, ← sq]; omega
      have hV_eq : r * r - s0 * s0 = V1 * V2 := by rw [← sq, ← sq]; omega
      have hU_eq : 2 * r * s0 = U := by linarith only [hU]
      have hchk := hpair.2 (by rw [hc_eq]; exact hc)
      rw [hU_eq, hV_eq, hc_eq] at hchk
      exact checkFloorOne_elim hp hn hr hV2_lt_U7 hn_le hpow_lt hchk

/-! ## 6. Unified `checkNS0Exact` scanner with pure-algebraic monotonicity -/

/-- Elementary Bernoulli lower bound for `0 ≤ x`. -/
private lemma one_add_mul_le_pow_nn {x : ℝ} (hx : 0 ≤ x) :
    ∀ k : ℕ, 1 + (k : ℝ) * x ≤ (1 + x) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := one_add_mul_le_pow_nn hx k
    have hmul : (1 + x) * (1 + (k : ℝ) * x) ≤ (1 + x) ^ (k + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left ih (by linarith)
    push_cast
    calc 1 + ((k : ℝ) + 1) * x
        ≤ 1 + ((k : ℝ) + 1) * x + (k : ℝ) * x ^ 2 := by
          have : (0 : ℝ) ≤ (k : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)
          linarith
      _ = (1 + x) * (1 + (k : ℝ) * x) := by ring
      _ ≤ (1 + x) ^ (k + 1) := hmul

/-- Pure 3-line Bernoulli-type upper bound: for `0 ≤ x` and `k * x ≤ 1`,
    `(1 + x)^k ≤ 1 + k * x + k^2 * x^2`. -/
private lemma one_add_pow_le_quad {x : ℝ} (hx : 0 ≤ x) :
    ∀ k : ℕ, (k : ℝ) * x ≤ 1 → (1 + x) ^ k ≤ 1 + (k : ℝ) * x + (k : ℝ) ^ 2 * x ^ 2
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' : (k : ℝ) * x ≤ 1 := by
      have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      nlinarith only [this, hx, hk]
    have ih := one_add_pow_le_quad hx k hk'
    have hmul : (1 + x) ^ (k + 1) ≤ (1 + x) * (1 + (k : ℝ) * x + (k : ℝ) ^ 2 * x ^ 2) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left ih (by linarith)
    have hkx3 : (k : ℝ) ^ 2 * x ^ 3 ≤ (k : ℝ) * x ^ 2 := by
      calc (k : ℝ) ^ 2 * x ^ 3 = (k : ℝ) * x ^ 2 * ((k : ℝ) * x) := by ring
        _ ≤ (k : ℝ) * x ^ 2 * 1 := mul_le_mul_of_nonneg_left hk' (by positivity)
        _ = (k : ℝ) * x ^ 2 := mul_one _
    push_cast at hk ⊢
    calc (1 + x) ^ (k + 1)
        ≤ (1 + x) * (1 + (k : ℝ) * x + (k : ℝ) ^ 2 * x ^ 2) := hmul
      _ = 1 + ((k : ℝ) + 1) * x + ((k : ℝ) + 1) ^ 2 * x ^ 2 -
            ((k : ℝ) * x ^ 2 - (k : ℝ) ^ 2 * x ^ 3) - x ^ 2 := by ring
      _ ≤ 1 + ((k : ℝ) + 1) * x + ((k : ℝ) + 1) ^ 2 * x ^ 2 := by linarith [hkx3, sq_nonneg x]

/-- Exact cleared-denominator function `f(r)` for `(g, n, s0)`. -/
private def fNS0 (K z s n g V1s s0 r : ℕ) : ℤ :=
  let bb := s0 * s0
  let const := (g * s0) ^ K * n ^ (K - s) * 2 ^ z
  ((V1s * (g * (r * r + bb)) ^ z : ℕ) : ℤ) -
  ((const * r ^ K : ℕ) : ℤ) -
  ((2 ^ (z - s) * (g * (r * r - bb)) ^ s : ℕ) : ℤ)

/-- Pure-algebraic step monotonicity: when `r ≥ max (2K^2 + 2s + 72s^2 + 2) (2√(K s0^2) + 2K + 2)`,
    `fNS0 r ≥ 0 → fNS0 (r + 1) > 0`! (ZERO `deriv`, ZERO `log`, ZERO `exp`!) -/
private lemma fNS0_step_pos {K z s n g V1s s0 r : ℕ}
    (hs1 : 1 ≤ s) (h2s : 2 * s < K) (hKz : z < K) (hK2z : K < 2 * z)
    (hn : 1 ≤ n) (hg : 1 ≤ g) (hV1s : 1 ≤ V1s) (hs0 : 1 ≤ s0)
    (hr_big : 2 * K * K + 2 * s + 72 * s * s + 2 ≤ r)
    (hr_sq : 4 * K * (s0 * s0) ≤ r * r)
    (hf : 0 ≤ fNS0 K z s n g V1s s0 r) :
    0 < fNS0 K z s n g V1s s0 (r + 1) := by
  let bb := s0 * s0
  have hK1 : 1 ≤ K := by omega
  have hr_pos : 0 < r := by omega
  have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hg_posR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hV1s_posR : (0 : ℝ) < (V1s : ℝ) := by exact_mod_cast hV1s
  have hs0_posR : (0 : ℝ) < (s0 : ℝ) := by exact_mod_cast hs0
  have hbb_posR : (0 : ℝ) < (bb : ℝ) := by exact_mod_cast (mul_pos hs0 hs0)
  have hbb_le : 2 * bb ≤ r * r := by
    have : 2 * bb ≤ 4 * K * bb := by nlinarith only [hK1]
    exact this.trans hr_sq
  have hbb_pos : 0 < bb := mul_pos hs0 hs0
  have hsub_pos : 0 < r * r - bb := by omega
  have hsub_posR : (0 : ℝ) < ((r * r - bb : ℕ) : ℝ) := by exact_mod_cast hsub_pos
  have hsub_eq : ((r * r - bb : ℕ) : ℝ) = (r : ℝ) ^ 2 - (bb : ℝ) := by
    have hle : bb ≤ r * r := by omega
    have : ((r * r - bb : ℕ) : ℝ) = ((r * r : ℕ) : ℝ) - (bb : ℝ) := Nat.cast_sub hle
    rw [this]; push_cast; ring
  have hsub_ge_half : (r : ℝ) ^ 2 / 2 ≤ ((r * r - bb : ℕ) : ℝ) := by
    rw [hsub_eq]
    have : 2 * (bb : ℝ) ≤ (r : ℝ) ^ 2 := by
      have : (2 * bb : ℝ) ≤ (r * r : ℝ) := by exact_mod_cast hbb_le
      push_cast at this; rw [← sq] at this; linarith
    linarith
  let A0 : ℝ := (V1s : ℝ) * ((g : ℝ) * ((r : ℝ) ^ 2 + (bb : ℝ))) ^ z
  let A1 : ℝ := (V1s : ℝ) * ((g : ℝ) * (((r + 1 : ℕ) : ℝ) ^ 2 + (bb : ℝ))) ^ z
  let B0 : ℝ := (g : ℝ) ^ K * (s0 : ℝ) ^ K * (n : ℝ) ^ (K - s) * (2 : ℝ) ^ z * (r : ℝ) ^ K
  let B1 : ℝ := (g : ℝ) ^ K * (s0 : ℝ) ^ K * (n : ℝ) ^ (K - s) * (2 : ℝ) ^ z * ((r + 1 : ℕ) : ℝ) ^ K
  let C0 : ℝ := (2 : ℝ) ^ (z - s) * ((g : ℝ) * ((r : ℝ) ^ 2 - (bb : ℝ))) ^ s
  let C1 : ℝ := (2 : ℝ) ^ (z - s) * ((g : ℝ) * (((r + 1 : ℕ) : ℝ) ^ 2 - (bb : ℝ))) ^ s
  have hA0_pos : 0 < A0 := by dsimp [A0]; positivity
  have hB0_pos : 0 < B0 := by dsimp [B0]; positivity
  have hC0_pos : 0 < C0 := by
    dsimp [C0]; rw [← hsub_eq]; positivity
  have hfR : B0 + C0 ≤ A0 := by
    have hR : (0 : ℝ) ≤ (fNS0 K z s n g V1s s0 r : ℝ) := by exact_mod_cast hf
    unfold fNS0 at hR
    have hA0_eq : ((V1s * (g * (r * r + s0 * s0)) ^ z : ℕ) : ℝ) = A0 := by
      dsimp [A0, bb]; push_cast; ring
    have hB0_eq : (((g * s0) ^ K * n ^ (K - s) * 2 ^ z * r ^ K : ℕ) : ℝ) = B0 := by
      dsimp [B0]; push_cast; ring
    have hC0_eq : ((2 ^ (z - s) * (g * (r * r - s0 * s0)) ^ s : ℕ) : ℝ) = C0 := by
      dsimp [C0]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul]
      change (2 : ℝ) ^ (z - s) * ((g : ℝ) * ((r * r - bb : ℕ) : ℝ)) ^ s = _
      rw [hsub_eq]
    rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
      hA0_eq, hB0_eq, hC0_eq] at hR
    linarith
  let mu : ℝ := (1 + 1 / (r : ℝ)) ^ K
  have hmu_pos : 0 < mu := by dsimp [mu]; positivity
  have hB_eq : B1 = mu * B0 := by
    dsimp [B1, B0, mu]
    have h1 : ((r + 1 : ℕ) : ℝ) = (1 + 1 / (r : ℝ)) * (r : ℝ) := by
      push_cast; rw [add_mul, one_mul, one_div_mul_cancel hr_posR.ne']
    rw [h1, mul_pow]; ring
  -- Claim 1: `mu * A0 < A1`
  have hA_gt : mu * A0 < A1 := by
    have hK_le_r : (K : ℝ) * (1 / (r : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one hr_posR]
      have : K ≤ r := by nlinarith only [hK1, hr_big]
      exact_mod_cast this
    have hmu_le : mu ≤ 1 + (K : ℝ) / (r : ℝ) + (K : ℝ) ^ 2 / (r : ℝ) ^ 2 := by
      have := one_add_pow_le_quad (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ)) K hK_le_r
      calc mu ≤ 1 + (K : ℝ) * (1 / (r : ℝ)) + (K : ℝ) ^ 2 * (1 / (r : ℝ)) ^ 2 := this
        _ = 1 + (K : ℝ) / (r : ℝ) + (K : ℝ) ^ 2 / (r : ℝ) ^ 2 := by ring
    let v : ℝ := (2 * (r : ℝ) + 1) / ((r : ℝ) ^ 2 + (bb : ℝ))
    have hbern : 1 + (z : ℝ) * v ≤ (1 + v) ^ z := one_add_mul_le_pow_nn (by positivity) z
    have hratio_gt : 1 + (K : ℝ) / (r : ℝ) + (K : ℝ) ^ 2 / (r : ℝ) ^ 2 < 1 + (z : ℝ) * v := by
      dsimp [v]
      have hden_pos : (0 : ℝ) < (r : ℝ) ^ 2 + (bb : ℝ) := by positivity
      have h1 : ((2 * z - K : ℕ) : ℝ) * (r : ℝ) ^ 3 >
          (K : ℝ) ^ 2 * (r : ℝ) ^ 2 + (K : ℝ) * (bb : ℝ) * (r : ℝ) + (K : ℝ) ^ 2 * (bb : ℝ) := by
        have hr_sqR : 4 * (K : ℝ) * (bb : ℝ) ≤ (r : ℝ) ^ 2 := by
          have h : ((4 * K * bb : ℕ) : ℝ) ≤ ((r * r : ℕ) : ℝ) := by exact_mod_cast hr_sq
          push_cast at h; rw [← sq] at h; exact h
        have hdz : (1 : ℝ) ≤ ((2 * z - K : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * z - K by omega)
        have hK_le_rR : (K : ℝ) ≤ (r : ℝ) := by
          have : K ≤ r := by nlinarith only [hK1, hr_big]
          exact_mod_cast this
        have hterm1 : (K : ℝ) ^ 2 * (r : ℝ) ^ 2 < (1 / 2 : ℝ) * (r : ℝ) ^ 3 := by
          have h2K2 : 2 * (K : ℝ) ^ 2 < (r : ℝ) := by
            have h : ((2 * K * K : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast (show 2 * K * K < r by omega)
            push_cast at h
            linarith [show (2 : ℝ) * (K : ℝ) * (K : ℝ) = 2 * (K : ℝ) ^ 2 by ring]
          have hmul := mul_lt_mul_of_pos_right h2K2 (sq_pos_of_pos hr_posR)
          linarith [show (r : ℝ) * (r : ℝ) ^ 2 = (r : ℝ) ^ 3 by ring]
        have hterm2 : (K : ℝ) * (bb : ℝ) * (r : ℝ) ≤ (1 / 4 : ℝ) * (r : ℝ) ^ 3 := by
          have hmul := mul_le_mul_of_nonneg_right hr_sqR hr_posR.le
          linarith [show (r : ℝ) ^ 2 * (r : ℝ) = (r : ℝ) ^ 3 by ring]
        have hterm3 : (K : ℝ) ^ 2 * (bb : ℝ) ≤ (1 / 4 : ℝ) * (r : ℝ) ^ 3 := by
          calc (K : ℝ) ^ 2 * (bb : ℝ) = (K : ℝ) * (bb : ℝ) * (K : ℝ) := by ring
            _ ≤ (K : ℝ) * (bb : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_left hK_le_rR (by positivity)
            _ ≤ (1 / 4 : ℝ) * (r : ℝ) ^ 3 := hterm2
        have hdz_r : (r : ℝ) ^ 3 ≤ ((2 * z - K : ℕ) : ℝ) * (r : ℝ) ^ 3 :=
          le_mul_of_one_le_left (by positivity) hdz
        linarith
      have hcast : ((2 * z - K : ℕ) : ℝ) = 2 * (z : ℝ) - (K : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast] at h1
      have hdiff_pos : 0 < (z : ℝ) * ((2 * (r : ℝ) + 1) / ((r : ℝ) ^ 2 + (bb : ℝ))) -
          ((K : ℝ) / (r : ℝ) + (K : ℝ) ^ 2 / (r : ℝ) ^ 2) := by
        have hnum : 0 < (2 * (z : ℝ) - (K : ℝ)) * (r : ℝ) ^ 3 -
            (K : ℝ) ^ 2 * (r : ℝ) ^ 2 - (K : ℝ) * (bb : ℝ) * (r : ℝ) - (K : ℝ) ^ 2 * (bb : ℝ) +
            (z : ℝ) * (r : ℝ) ^ 2 := by
          have hzr : (0 : ℝ) ≤ (z : ℝ) * (r : ℝ) ^ 2 := by positivity
          linarith
        have heq : (z : ℝ) * ((2 * (r : ℝ) + 1) / ((r : ℝ) ^ 2 + (bb : ℝ))) -
            ((K : ℝ) / (r : ℝ) + (K : ℝ) ^ 2 / (r : ℝ) ^ 2) =
            ((2 * (z : ℝ) - (K : ℝ)) * (r : ℝ) ^ 3 -
              (K : ℝ) ^ 2 * (r : ℝ) ^ 2 - (K : ℝ) * (bb : ℝ) * (r : ℝ) - (K : ℝ) ^ 2 * (bb : ℝ) +
              (z : ℝ) * (r : ℝ) ^ 2) / ((r : ℝ) ^ 2 * ((r : ℝ) ^ 2 + (bb : ℝ))) := by
          field_simp; ring
        rw [heq]
        exact div_pos hnum (by positivity)
      linarith
    have hA_eq : A1 = (1 + v) ^ z * A0 := by
      dsimp [A1, A0, v]
      have hden_ne : (r : ℝ) ^ 2 + (bb : ℝ) ≠ 0 := by positivity
      have hstep : (g : ℝ) * (((r + 1 : ℕ) : ℝ) ^ 2 + (bb : ℝ)) =
          (1 + (2 * (r : ℝ) + 1) / ((r : ℝ) ^ 2 + (bb : ℝ))) * ((g : ℝ) * ((r : ℝ) ^ 2 + (bb : ℝ))) := by
        push_cast; field_simp; ring
      rw [hstep, mul_pow]; ring
    rw [hA_eq]
    exact mul_lt_mul_of_pos_right ((hmu_le.trans_lt hratio_gt).trans_le hbern) hA0_pos
  -- Claim 2: `C1 < mu * C0`
  have hC_lt : C1 < mu * C0 := by
    let u : ℝ := (2 * (r : ℝ) + 1) / ((r : ℝ) ^ 2 - (bb : ℝ))
    have hden_pos : (0 : ℝ) < (r : ℝ) ^ 2 - (bb : ℝ) := by rw [← hsub_eq]; exact hsub_posR
    have hu_nn : 0 ≤ u := by dsimp [u]; positivity
    have hu_le : u ≤ 6 / (r : ℝ) := by
      dsimp [u]
      rw [div_le_div_iff₀ hden_pos hr_posR]
      have h1 : (r : ℝ) ^ 2 / 2 ≤ (r : ℝ) ^ 2 - (bb : ℝ) := by rw [← hsub_eq]; exact hsub_ge_half
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
      nlinarith only [h1, hr1]
    have hsu_le1 : (s : ℝ) * u ≤ 1 := by
      have h6s : 6 * (s : ℝ) ≤ (r : ℝ) := by
        have : 6 * s ≤ r := by nlinarith only [hs1, hr_big]
        exact_mod_cast this
      calc (s : ℝ) * u ≤ (s : ℝ) * (6 / (r : ℝ)) := mul_le_mul_of_nonneg_left hu_le (by positivity)
        _ = (6 * (s : ℝ)) / (r : ℝ) := by ring
        _ ≤ 1 := (div_le_one hr_posR).mpr h6s
    have hCu_le : (1 + u) ^ s ≤ 1 + (s : ℝ) * u + (s : ℝ) ^ 2 * u ^ 2 :=
      one_add_pow_le_quad hu_nn s hsu_le1
    have hmu_ge : 1 + (K : ℝ) / (r : ℝ) ≤ mu := by
      have h1 := one_add_mul_le_pow_nn (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ)) K
      rwa [mul_one_div] at h1
    have hcmp : 1 + (s : ℝ) * u + (s : ℝ) ^ 2 * u ^ 2 < 1 + (K : ℝ) / (r : ℝ) := by
      have hs2u2 : (s : ℝ) ^ 2 * u ^ 2 ≤ 36 * (s : ℝ) ^ 2 / (r : ℝ) ^ 2 := by
        have hu2 : u ^ 2 ≤ (6 / (r : ℝ)) ^ 2 := pow_le_pow_left₀ hu_nn hu_le 2
        calc (s : ℝ) ^ 2 * u ^ 2 ≤ (s : ℝ) ^ 2 * (6 / (r : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hu2 (sq_nonneg _)
          _ = 36 * (s : ℝ) ^ 2 / (r : ℝ) ^ 2 := by ring
      have hcore : (s : ℝ) * (2 * (r : ℝ) + 1) / ((r : ℝ) ^ 2 - (bb : ℝ)) +
          36 * (s : ℝ) ^ 2 / (r : ℝ) ^ 2 < (K : ℝ) / (r : ℝ) := by
        have hr_sqR : 4 * (K : ℝ) * (bb : ℝ) ≤ (r : ℝ) ^ 2 := by
          have h : ((4 * K * bb : ℕ) : ℝ) ≤ ((r * r : ℕ) : ℝ) := by exact_mod_cast hr_sq
          push_cast at h; rw [← sq] at h; exact h
        have hK2s : (1 : ℝ) ≤ (K : ℝ) - 2 * (s : ℝ) := by
          have : 1 ≤ K - 2 * s := by omega
          have h1 : (1 : ℝ) ≤ ((K - 2 * s : ℕ) : ℝ) := by exact_mod_cast this
          rw [Nat.cast_sub h2s.le] at h1; push_cast at h1; exact h1
        have hsub_ge : (r : ℝ) ^ 2 / 2 ≤ (r : ℝ) ^ 2 - (bb : ℝ) := by rw [← hsub_eq]; exact hsub_ge_half
        have hmain : ((K : ℝ) - 2 * (s : ℝ)) * (r : ℝ) ^ 2 >
            (K : ℝ) * (bb : ℝ) + ((s : ℝ) + 36 * (s : ℝ) ^ 2) * (r : ℝ) := by
          have h1 : (r : ℝ) ^ 2 ≤ ((K : ℝ) - 2 * (s : ℝ)) * (r : ℝ) ^ 2 :=
            le_mul_of_one_le_left (sq_nonneg _) hK2s
          have h2 : (K : ℝ) * (bb : ℝ) < (1 / 2 : ℝ) * (r : ℝ) ^ 2 := by
            have hKbb_pos : (0 : ℝ) < (K : ℝ) * (bb : ℝ) := mul_pos hK_posR hbb_posR
            linarith
          have h3 : ((s : ℝ) + 36 * (s : ℝ) ^ 2) * (r : ℝ) < (1 / 2 : ℝ) * (r : ℝ) ^ 2 := by
            have hs36 : 2 * ((s : ℝ) + 36 * (s : ℝ) ^ 2) < (r : ℝ) := by
              have hltN : 2 * (s + 36 * s * s) < r := by
                have heq : 2 * (s + 36 * s * s) = 2 * s + 72 * s * s := by ring
                omega
              have h : ((2 * (s + 36 * s * s) : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast hltN
              push_cast at h
              linarith [show (s : ℝ) * (s : ℝ) = (s : ℝ) ^ 2 by ring]
            have hmul := mul_lt_mul_of_pos_right hs36 hr_posR
            linarith [show (r : ℝ) * (r : ℝ) = (r : ℝ) ^ 2 by ring]
          linarith
        have hnum_pos : 0 < (K : ℝ) * (r : ℝ) * ((r : ℝ) ^ 2 - (bb : ℝ)) -
            (s : ℝ) * (2 * (r : ℝ) + 1) * (r : ℝ) ^ 2 -
            36 * (s : ℝ) ^ 2 * ((r : ℝ) ^ 2 - (bb : ℝ)) := by
          have hmul_r := mul_lt_mul_of_pos_right hmain hr_posR
          have h36 : (0 : ℝ) ≤ 36 * (s : ℝ) ^ 2 * (bb : ℝ) := by positivity
          linarith
        have heq : (K : ℝ) / (r : ℝ) -
            ((s : ℝ) * (2 * (r : ℝ) + 1) / ((r : ℝ) ^ 2 - (bb : ℝ)) +
              36 * (s : ℝ) ^ 2 / (r : ℝ) ^ 2) =
            ((K : ℝ) * (r : ℝ) * ((r : ℝ) ^ 2 - (bb : ℝ)) -
              (s : ℝ) * (2 * (r : ℝ) + 1) * (r : ℝ) ^ 2 -
              36 * (s : ℝ) ^ 2 * ((r : ℝ) ^ 2 - (bb : ℝ))) /
            ((r : ℝ) ^ 2 * ((r : ℝ) ^ 2 - (bb : ℝ))) := by
          field_simp; ring
        have := div_pos hnum_pos (mul_pos (sq_pos_of_pos hr_posR) hden_pos)
        linarith
      dsimp [u] at hs2u2 ⊢
      rw [← mul_div_assoc]
      linarith
    have hC_eq : C1 = (1 + u) ^ s * C0 := by
      dsimp [C1, C0, u]
      have hden_ne : (r : ℝ) ^ 2 - (bb : ℝ) ≠ 0 := hden_pos.ne'
      have hstep : (g : ℝ) * (((r + 1 : ℕ) : ℝ) ^ 2 - (bb : ℝ)) =
          (1 + (2 * (r : ℝ) + 1) / ((r : ℝ) ^ 2 - (bb : ℝ))) * ((g : ℝ) * ((r : ℝ) ^ 2 - (bb : ℝ))) := by
        push_cast; field_simp; ring
      rw [hstep, mul_pow]; ring
    rw [hC_eq]
    exact mul_lt_mul_of_pos_right ((hCu_le.trans_lt hcmp).trans_le hmu_ge) hC0_pos
  -- Combine: A1 > mu * A0 ≥ mu * (B0 + C0) = B1 + mu * C0 > B1 + C1!
  have hfinalR : B1 + C1 < A1 := by
    calc B1 + C1 < B1 + mu * C0 := by linarith
      _ = mu * (B0 + C0) := by rw [hB_eq]; ring
      _ ≤ mu * A0 := mul_le_mul_of_nonneg_left hfR hmu_pos.le
      _ < A1 := hA_gt
  have hsub1_eq : (((r + 1) * (r + 1) - bb : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) ^ 2 - (bb : ℝ) := by
    have hle : bb ≤ (r + 1) * (r + 1) := by nlinarith only [hbb_le]
    have : (((r + 1) * (r + 1) - bb : ℕ) : ℝ) = (((r + 1) * (r + 1) : ℕ) : ℝ) - (bb : ℝ) := Nat.cast_sub hle
    rw [this]; push_cast; ring
  have hcast : (0 : ℝ) < (fNS0 K z s n g V1s s0 (r + 1) : ℝ) := by
    unfold fNS0
    have hA1_eq : ((V1s * (g * ((r + 1) * (r + 1) + s0 * s0)) ^ z : ℕ) : ℝ) = A1 := by
      dsimp [A1, bb]; push_cast; ring
    have hB1_eq : (((g * s0) ^ K * n ^ (K - s) * 2 ^ z * (r + 1) ^ K : ℕ) : ℝ) = B1 := by
      dsimp [B1]; push_cast; ring
    have hC1_eq : ((2 ^ (z - s) * (g * ((r + 1) * (r + 1) - s0 * s0)) ^ s : ℕ) : ℝ) = C1 := by
      dsimp [C1]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul]
      change (2 : ℝ) ^ (z - s) * ((g : ℝ) * (((r + 1) * (r + 1) - bb : ℕ) : ℝ)) ^ s = _
      rw [hsub1_eq]
    rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
      hA1_eq, hB1_eq, hC1_eq]
    linarith
  exact_mod_cast hcast

private lemma fNS0_pos_of_gt {K z s n g V1s s0 start r r' : ℕ}
    (hs1 : 1 ≤ s) (h2s : 2 * s < K) (hKz : z < K) (hK2z : K < 2 * z)
    (hn : 1 ≤ n) (hg : 1 ≤ g) (hV1s : 1 ≤ V1s) (hs0 : 1 ≤ s0)
    (hbig : 2 * K * K + 2 * s + 72 * s * s + 2 ≤ start)
    (hsq : 4 * K * (s0 * s0) ≤ start * start)
    (hstart : start ≤ r) (hlt : r < r')
    (hf : 0 ≤ fNS0 K z s n g V1s s0 r) :
    0 < fNS0 K z s n g V1s s0 r' := by
  induction r' with
  | zero => omega
  | succ m ih =>
    have hm_big : 2 * K * K + 2 * s + 72 * s * s + 2 ≤ m := by omega
    have hm_sq : 4 * K * (s0 * s0) ≤ m * m :=
      hsq.trans (Nat.mul_le_mul (by omega) (by omega))
    by_cases heq : m = r
    · subst heq
      exact fNS0_step_pos hs1 h2s hKz hK2z hn hg hV1s hs0 hm_big hm_sq hf
    · exact fNS0_step_pos hs1 h2s hKz hK2z hn hg hV1s hs0 hm_big hm_sq (ih (by omega)).le

private def linLoopR (f : ℕ → ℤ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, lo, hi =>
    if hi < lo then true
    else if f lo == 0 then false
    else linLoopR f fuel (lo + 1) hi

private lemma linLoopR_sound (f : ℕ → ℤ) :
    ∀ fuel lo hi : ℕ, hi < lo + fuel → linLoopR f fuel lo hi = true →
      ∀ r : ℕ, lo ≤ r → r ≤ hi → f r ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro lo hi hspan _ r h1 h2; omega
  | succ fuel' ih =>
    intro lo hi hspan hok r h1 h2
    unfold linLoopR at hok
    rw [ite_eq_right (by omega : ¬ (hi < lo))] at hok
    by_cases hz : f lo == 0
    · simp [hz] at hok
    rw [ite_eq_right hz] at hok
    by_cases heq : r = lo
    · subst heq; simpa using hz
    · exact ih (lo + 1) hi (by omega) hok r (by omega) h2

private def bsearchR (f : ℕ → ℤ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, lo, hi =>
    if hi < lo then true
    else
      let mid := (lo + hi) / 2
      let y := f mid
      if y == 0 then false
      else if y < 0 then bsearchR f fuel (mid + 1) hi
      else if mid = lo then true
      else bsearchR f fuel lo (mid - 1)

private def checkNS0S0 (K z s n g V1s R scale B : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, s0 =>
    if B < s0 then true
    else
      let ok :=
        if g == 1 && s0 % 2 == 0 then true
        else
          let deg := 2 * z - K
          let bb := s0 * s0
          let baseRhs := scale * s0 ^ K
          let rLo := max (s0 + 1) (floorRoot baseRhs deg)
          let rHi := min R (floorRoot (5 * 2 ^ z * baseRhs / 4) deg + 1)
          if rHi < rLo then true
          else
            let start := max (2 * K * K + 2 * s + 72 * s * s + 2) (2 * Nat.sqrt (K * bb) + 2 * K + 2)
            let linHi := min rHi (start - 1)
            let okLin := if linHi < rLo then true else linLoopR (fNS0 K z s n g V1s s0) (linHi - rLo + 1) rLo linHi
            let bsLo := max rLo start
            let okBs := if rHi < bsLo then true else bsearchR (fNS0 K z s n g V1s s0) 64 bsLo rHi
            okLin && okBs
      ok && checkNS0S0 K z s n g V1s R scale B fuel (s0 + 1)

private def checkNS0G (K z s n V1s cMax g : ℕ) : Bool :=
  let deg := 2 * z - K
  let R := Nat.sqrt (2 * cMax / g) + 1
  let scale := (n * g) ^ (K - z)
  let B := floorRoot (R ^ deg / scale) K
  checkNS0S0 K z s n g V1s R scale B B 1

private def checkNS0Loop (K z s cMax : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, n =>
    let V1s := n ^ (z - s)
    let okN :=
      if n == 1 then
        checkNS0G K z s 1 1 cMax 1 && checkNS0G K z s 1 1 cMax 2
      else
        let V1 := floorRoot V1s s
        if V1 ^ s != V1s then true
        else checkNS0G K z s n V1s cMax 1 && checkNS0G K z s n V1s cMax 2
    okN && checkNS0Loop K z s cMax fuel (n + 1)

/-- Main entry point for `checkNS0Exact` scanning `n ∈ [nLo, nHi]`, `c ≤ cMax`. -/
def checkNS0Exact (K z s nLo nHi cMax : ℕ) : Bool :=
  if nHi < nLo then true
  else checkNS0Loop K z s cMax (nHi - nLo + 1) nLo

private lemma checkNS0S0_sound {K z s n g V1s R scale B s0 r : ℕ}
    (hs1 : 1 ≤ s) (h2s : 2 * s < K) (hKz : z < K) (hK2z : K < 2 * z)
    (hn : 1 ≤ n) (hg : g = 1 ∨ g = 2) (hV1s : 1 ≤ V1s)
    (hs01 : 1 ≤ s0) (hs0B : s0 ≤ B)
    (hpar : g = 1 → s0 % 2 = 1)
    (hdeg_eq : scale = (n * g) ^ (K - z))
    (hr_lo1 : s0 < r) (hr_lo2 : floorRoot (scale * s0 ^ K) (2 * z - K) ≤ r)
    (hr_hi1 : r ≤ R) (hr_hi2 : r ≤ floorRoot (5 * 2 ^ z * (scale * s0 ^ K) / 4) (2 * z - K) + 1)
    (hr_lt64 : R + 1 < 2 ^ 64)
    (hok : checkNS0S0 K z s n g V1s R scale B B 1 = true) :
    fNS0 K z s n g V1s s0 r ≠ 0 := by
  have hstep : ∀ fuel a : ℕ, a + fuel = B + 1 →
      checkNS0S0 K z s n g V1s R scale B fuel a = true →
      a ≤ s0 → s0 ≤ B →
      let deg := 2 * z - K
      let bb := s0 * s0
      let baseRhs := scale * s0 ^ K
      let rLo := max (s0 + 1) (floorRoot baseRhs deg)
      let rHi := min R (floorRoot (5 * 2 ^ z * baseRhs / 4) deg + 1)
      let start := max (2 * K * K + 2 * s + 72 * s * s + 2) (2 * Nat.sqrt (K * bb) + 2 * K + 2)
      let linHi := min rHi (start - 1)
      let bsLo := max rLo start
      (linHi < rLo ∨ linLoopR (fNS0 K z s n g V1s s0) (linHi - rLo + 1) rLo linHi = true) ∧
      (rHi < bsLo ∨ bsearchR (fNS0 K z s n g V1s s0) 64 bsLo rHi = true) := by
    intro fuel
    induction fuel with
    | zero => intro a ha _ h1 h2; omega
    | succ f ih =>
      intro a ha h h1 h2
      unfold checkNS0S0 at h
      rw [ite_eq_right (by omega : ¬ (B < a)), Bool.and_eq_true] at h
      by_cases heq : s0 = a
      · subst heq
        have hok1 := h.1
        have hnot_par : ¬ ((g == 1 && s0 % 2 == 0) = true) := by
          simp only [Bool.and_eq_true, beq_iff_eq]
          rintro ⟨hg1, hs0e⟩
          have := hpar hg1; omega
        rw [ite_eq_right hnot_par] at hok1
        have hrLo_le : max (s0 + 1) (floorRoot (scale * s0 ^ K) (2 * z - K)) ≤ r :=
          max_le (by omega) hr_lo2
        have hr_le_rHi : r ≤ min R (floorRoot (5 * 2 ^ z * (scale * s0 ^ K) / 4) (2 * z - K) + 1) :=
          le_min hr_hi1 hr_hi2
        rw [ite_eq_right (by omega), Bool.and_eq_true] at hok1
        constructor
        · by_cases hl : min (min R (floorRoot (5 * 2 ^ z * (scale * s0 ^ K) / 4) (2 * z - K) + 1))
              (max (2 * K * K + 2 * s + 72 * s * s + 2) (2 * Nat.sqrt (K * (s0 * s0)) + 2 * K + 2) - 1) <
              max (s0 + 1) (floorRoot (scale * s0 ^ K) (2 * z - K))
          · exact Or.inl hl
          · exact Or.inr (by have := hok1.1; rwa [ite_eq_right hl] at this)
        · by_cases hb : min R (floorRoot (5 * 2 ^ z * (scale * s0 ^ K) / 4) (2 * z - K) + 1) <
              max (max (s0 + 1) (floorRoot (scale * s0 ^ K) (2 * z - K)))
                (max (2 * K * K + 2 * s + 72 * s * s + 2) (2 * Nat.sqrt (K * (s0 * s0)) + 2 * K + 2))
          · exact Or.inl hb
          · exact Or.inr (by have := hok1.2; rwa [ite_eq_right hb] at this)
      · exact ih (a + 1) (by omega) h.2 (by omega) h2
  have ⟨hLin, hBs⟩ := hstep B 1 (by omega) hok hs01 hs0B
  set rLo := max (s0 + 1) (floorRoot (scale * s0 ^ K) (2 * z - K))
  set rHi := min R (floorRoot (5 * 2 ^ z * (scale * s0 ^ K) / 4) (2 * z - K) + 1)
  set start := max (2 * K * K + 2 * s + 72 * s * s + 2) (2 * Nat.sqrt (K * (s0 * s0)) + 2 * K + 2)
  have hrLo_le : rLo ≤ r := max_le (by omega) hr_lo2
  have hr_le_rHi : r ≤ rHi := le_min hr_hi1 hr_hi2
  by_cases hlt_st : r < start
  · have hle_lin : r ≤ min rHi (start - 1) := le_min hr_le_rHi (by omega)
    rcases hLin with hbad | hokL
    · omega
    · exact linLoopR_sound _ _ _ _ (by omega) hokL r hrLo_le hle_lin
  · have hge_bs : max rLo start ≤ r := max_le hrLo_le (by omega)
    rcases hBs with hbad | hokB
    · omega
    · have hsq_st : 4 * K * (s0 * s0) ≤ start * start := by
        have hsqrt_le : 2 * Nat.sqrt (K * (s0 * s0)) + 2 ≤ start := by
          calc 2 * Nat.sqrt (K * (s0 * s0)) + 2 ≤ 2 * Nat.sqrt (K * (s0 * s0)) + 2 * K + 2 := by omega
            _ ≤ start := le_max_right _ _
        have hlt_sq : K * (s0 * s0) < (Nat.sqrt (K * (s0 * s0)) + 1) ^ 2 := by
          simpa [sq] using Nat.lt_succ_sqrt (K * (s0 * s0))
        have h1 : 4 * (K * (s0 * s0)) < 4 * (Nat.sqrt (K * (s0 * s0)) + 1) ^ 2 := by omega
        have h2 : 4 * (Nat.sqrt (K * (s0 * s0)) + 1) ^ 2 = (2 * Nat.sqrt (K * (s0 * s0)) + 2) ^ 2 := by ring
        have h3 : (2 * Nat.sqrt (K * (s0 * s0)) + 2) ^ 2 ≤ start * start := by
          rw [sq]; exact Nat.mul_le_mul hsqrt_le hsqrt_le
        calc 4 * K * (s0 * s0) = 4 * (K * (s0 * s0)) := by ring
          _ ≤ 4 * (Nat.sqrt (K * (s0 * s0)) + 1) ^ 2 := by omega
          _ = (2 * Nat.sqrt (K * (s0 * s0)) + 2) ^ 2 := h2
          _ ≤ start * start := h3
      have hbig_st : 2 * K * K + 2 * s + 72 * s * s + 2 ≤ start := le_max_left _ _
      have hg1 : 1 ≤ g := by rcases hg with rfl | rfl <;> omega
      have hbs_from : ∀ fuel lo hi : ℕ, start ≤ lo → hi + 1 < lo + 2 ^ fuel →
          bsearchR (fNS0 K z s n g V1s s0) fuel lo hi = true →
          ∀ x : ℕ, lo ≤ x → x ≤ hi → fNS0 K z s n g V1s s0 x ≠ 0 := by
        intro fuel
        induction fuel with
        | zero => intro lo hi _ hspan _ x h1 h2; simp at hspan; omega
        | succ fuel' ih =>
          intro lo hi hst hspan hok' x h1 h2 hfx
          unfold bsearchR at hok'
          rw [ite_eq_right (by omega : ¬ (hi < lo))] at hok'
          set mid := (lo + hi) / 2
          by_cases hz : fNS0 K z s n g V1s s0 mid == 0
          · simp [hz] at hok'
          rw [ite_eq_right hz] at hok'
          have hne : fNS0 K z s n g V1s s0 mid ≠ 0 := by simpa using hz
          by_cases hneg : fNS0 K z s n g V1s s0 mid < 0
          · rw [ite_eq_left hneg] at hok'
            have hx_gt : mid < x := by
              by_contra hle; push Not at hle
              by_cases heq : x = mid
              · subst heq; exact hne hfx
              · have := fNS0_pos_of_gt hs1 h2s hKz hK2z hn hg1 hV1s hs01 hbig_st hsq_st
                  (by omega : start ≤ x) (by omega : x < mid) hfx.ge
                omega
            exact ih (mid + 1) hi (by omega) (by rw [pow_succ] at hspan; omega) hok' x (by omega) h2 hfx
          · rw [ite_eq_right hneg] at hok'
            have hpos : 0 < fNS0 K z s n g V1s s0 mid := by omega
            have hx_lt : x < mid := by
              by_contra hge; push Not at hge
              by_cases heq : x = mid
              · subst heq; exact hne hfx
              · have := fNS0_pos_of_gt hs1 h2s hKz hK2z hn hg1 hV1s hs01 hbig_st hsq_st
                  (by omega : start ≤ mid) (by omega : mid < x) hpos.le
                omega
            by_cases hml : mid = lo
            · omega
            · rw [ite_eq_right hml] at hok'
              exact ih lo (mid - 1) hst (by rw [pow_succ] at hspan; omega) hok' x h1 (by omega) hfx
      exact hbs_from 64 (max rLo start) rHi (le_max_right _ _)
        (by have : rHi ≤ R := min_le_left _ _; omega) hokB r hge_bs hr_le_rHi

private lemma checkNS0Exact_sound {K z s nLo nHi cMax U V c n V1 V2 : ℕ}
    (hp : PythPrim U V c) (hs1 : 1 ≤ s) (h2s : 2 * s < K) (hKz : z < K) (hK2z : K < 2 * z)
    (hnLo : 1 ≤ nLo) (hn_lo : nLo ≤ n) (hn_hi : n ≤ nHi) (hc_le : c ≤ cMax)
    (hV_eq : V = V1 * V2) (hV1_pos : 1 ≤ V1) (hV2_pos : 1 ≤ V2)
    (hV1_eq : V1 ^ s = n ^ (z - s))
    (heq : U ^ K * n ^ (K - z) + V2 ^ s = c ^ z)
    (hbounds_ok : cMax < 2 ^ 100 ∧ (2 * cMax + 1) ^ (2 * z - K) < 2 ^ 260 ∧
      5 * 2 ^ z * ((2 * cMax + 1) ^ (2 * z - K)) < 2 ^ 260 ∧
      n ^ (z - s) < 2 ^ 260 ∧ Nat.sqrt (2 * cMax) + 2 < 2 ^ 64)
    (hok : checkNS0Exact K z s nLo nHi cMax = true) : False := by
  have hgo : ∀ fuel a : ℕ, a + fuel = nHi + 1 → checkNS0Loop K z s cMax fuel a = true →
      a ≤ n → n ≤ nHi → checkNS0G K z s n (n ^ (z - s)) cMax 1 = true ∧
        checkNS0G K z s n (n ^ (z - s)) cMax 2 = true := by
    intro fuel
    induction fuel with
    | zero => intro a ha _ h1 h2; omega
    | succ f ih =>
      intro a ha h h1 h2
      unfold checkNS0Loop at h
      rw [Bool.and_eq_true] at h
      by_cases heq' : n = a
      · subst heq'
        have hn1' := h.1
        by_cases h1n : n = 1
        · subst h1n; simpa using hn1'
        · rw [ite_eq_right (by simp [h1n])] at hn1'
          have hV1r : floorRoot (n ^ (z - s)) s = V1 :=
            floorRoot_eq_of_pow hs1 hbounds_ok.2.2.2.1 hV1_eq
          rw [hV1r, ite_eq_right (by simp [hV1_eq])] at hn1'
          rwa [Bool.and_eq_true] at hn1'
      · exact ih (a + 1) (by omega) h.2 (by omega) h2
  unfold checkNS0Exact at hok
  rw [ite_eq_right (by omega : ¬ (nHi < nLo))] at hok
  have ⟨hok1, hok2⟩ := hgo (nHi - nLo + 1) nLo (by omega) hok hn_lo hn_hi
  have ⟨_, _, hc5, _, _, hVc⟩ := pyth_bounds hp
  obtain ⟨g, r, s0, hg, hs01, hs0r, hcop_rs, hadd, hsub, hU⟩ := pyth_param hp
  have hg_pos : 1 ≤ g := by rcases hg with rfl | rfl <;> omega
  -- Prove fNS0 = 0
  have h2c : g * (r * r + s0 * s0) = 2 * c := by rcases hg with rfl | rfl <;> (rw [← sq, ← sq]; omega)
  have h2V : g * (r * r - s0 * s0) = 2 * V := by rcases hg with rfl | rfl <;> (rw [← sq, ← sq]; omega)
  have hzero : fNS0 K z s n g (n ^ (z - s)) s0 r = 0 := by
    unfold fNS0
    dsimp only
    have h1 : n ^ (z - s) * (g * (r * r + s0 * s0)) ^ z = 2 ^ z * V1 ^ s * c ^ z := by
      rw [h2c, mul_pow, hV1_eq]; ring
    have h2 : (g * s0) ^ K * n ^ (K - s) * 2 ^ z * r ^ K = 2 ^ z * V1 ^ s * (U ^ K * n ^ (K - z)) := by
      have hU' : U = g * r * s0 := hU
      have hKs : K - s = (z - s) + (K - z) := by omega
      rw [hU', hV1_eq, hKs, pow_add, mul_pow, mul_pow, mul_pow]; ring
    have h3 : 2 ^ (z - s) * (g * (r * r - s0 * s0)) ^ s = 2 ^ z * V1 ^ s * V2 ^ s := by
      rw [h2V, mul_pow, hV_eq, mul_pow]
      calc 2 ^ (z - s) * (2 ^ s * (V1 ^ s * V2 ^ s))
          = (2 ^ (z - s) * 2 ^ s) * V1 ^ s * V2 ^ s := by ring
        _ = 2 ^ z * V1 ^ s * V2 ^ s := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [h1, h2, h3]
    have hsum : 2 ^ z * V1 ^ s * (U ^ K * n ^ (K - z)) + 2 ^ z * V1 ^ s * V2 ^ s =
        2 ^ z * V1 ^ s * c ^ z := by rw [← mul_add, heq]
    omega
  -- Prove bounds on r and s0
  let deg := 2 * z - K
  let R := Nat.sqrt (2 * cMax / g) + 1
  let scale := (n * g) ^ (K - z)
  let baseRhs := scale * s0 ^ K
  have hr_le_R : r ≤ R := by
    have hsq : r ^ 2 ≤ 2 * cMax / g := by
      have : g * r ^ 2 ≤ 2 * cMax := by linarith only [hadd, hVc, hc_le]
      exact (Nat.le_div_iff_mul_le hg_pos).mpr (by rwa [mul_comm])
    exact (Nat.le_sqrt.mpr (by simpa [sq] using hsq)).trans (Nat.le_succ _)
  have hbase_lt_r : baseRhs < r ^ deg := by
    have h1 : U ^ K * n ^ (K - z) < c ^ z := by have := pow_pos (by omega : 0 < V2) s; omega
    have hc_lt : c < g * r ^ 2 := by linarith only [hadd, hp.2.1]
    have h2 : (g * r * s0) ^ K * n ^ (K - z) < (g * r ^ 2) ^ z :=
      lt_of_lt_of_le (hU ▸ h1) (Nat.pow_le_pow_left hc_lt.le z)
    have h3 : g ^ z * r ^ K * baseRhs < g ^ z * r ^ K * r ^ deg := by
      calc g ^ z * r ^ K * baseRhs
          = g ^ K * r ^ K * s0 ^ K * n ^ (K - z) := by
            dsimp [baseRhs, scale]; rw [mul_comm n g, mul_pow]
            have : g ^ z * g ^ (K - z) = g ^ K := by rw [← pow_add, Nat.add_sub_of_le hKz.le]
            calc g ^ z * r ^ K * (g ^ (K - z) * n ^ (K - z) * s0 ^ K)
                = (g ^ z * g ^ (K - z)) * r ^ K * s0 ^ K * n ^ (K - z) := by ring
              _ = _ := by rw [this]
        _ = (g * r * s0) ^ K * n ^ (K - z) := by rw [mul_pow, mul_pow]
        _ < (g * r ^ 2) ^ z := h2
        _ = g ^ z * r ^ K * r ^ deg := by
            rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add, show K + deg = 2 * z by dsimp [deg]; omega]
    exact lt_of_mul_lt_mul_left h3 (Nat.zero_le _)
  have hbase_lt260 : baseRhs < 2 ^ 260 := by
    have hR_le : R ≤ 2 * cMax + 1 := by
      have : Nat.sqrt (2 * cMax / g) ≤ 2 * cMax :=
        (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
      omega
    calc baseRhs < r ^ deg := hbase_lt_r
      _ ≤ R ^ deg := Nat.pow_le_pow_left hr_le_R deg
      _ ≤ (2 * cMax + 1) ^ deg := Nat.pow_le_pow_left hR_le deg
      _ < 2 ^ 260 := hbounds_ok.2.1
  have hr_lo2 : floorRoot baseRhs deg ≤ r := le_floorRoot_of_le_pow (by omega) hbase_lt260 hbase_lt_r.le
  have hV2_lt_c : V2 < c := lt_of_le_of_lt (Nat.le_mul_of_pos_left V2 hV1_pos) (hV_eq ▸ hVc)
  have h4r_le : 4 * r ^ deg ≤ 5 * 2 ^ z * baseRhs := by
    have h5V : 5 * V2 ^ s ≤ c ^ z := by
      calc 5 * V2 ^ s ≤ c * c ^ s := Nat.mul_le_mul hc5 (Nat.pow_le_pow_left hV2_lt_c.le s)
        _ = c ^ (s + 1) := by rw [pow_succ']
        _ ≤ c ^ z := Nat.pow_le_pow_right (by omega) (by omega)
    have h4c : 4 * c ^ z ≤ 5 * (U ^ K * n ^ (K - z)) := by omega
    have hgr : g * r ^ 2 ≤ 2 * c := by linarith only [hadd, hVc]
    have h1 : 4 * (g * r ^ 2) ^ z ≤ 5 * 2 ^ z * (U ^ K * n ^ (K - z)) := by
      calc 4 * (g * r ^ 2) ^ z ≤ 4 * (2 * c) ^ z := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hgr z)
        _ = 2 ^ z * (4 * c ^ z) := by rw [mul_pow]; ring
        _ ≤ 2 ^ z * (5 * (U ^ K * n ^ (K - z))) := Nat.mul_le_mul_left _ h4c
        _ = 5 * 2 ^ z * (U ^ K * n ^ (K - z)) := by ring
    have h2 : g ^ z * r ^ K * (4 * r ^ deg) ≤ g ^ z * r ^ K * (5 * 2 ^ z * baseRhs) := by
      calc g ^ z * r ^ K * (4 * r ^ deg)
          = 4 * (g * r ^ 2) ^ z := by
            rw [mul_pow, ← pow_mul, show 2 * z = K + deg by dsimp [deg]; omega, pow_add]; ring
        _ ≤ 5 * 2 ^ z * (U ^ K * n ^ (K - z)) := h1
        _ = g ^ z * r ^ K * (5 * 2 ^ z * baseRhs) := by
            rw [hU]; dsimp [baseRhs, scale]; rw [mul_pow, mul_pow, mul_comm n g, mul_pow]
            have : g ^ z * g ^ (K - z) = g ^ K := by rw [← pow_add, Nat.add_sub_of_le hKz.le]
            calc 5 * 2 ^ z * (g ^ K * r ^ K * s0 ^ K * n ^ (K - z))
                = 5 * 2 ^ z * ((g ^ z * g ^ (K - z)) * r ^ K * s0 ^ K * n ^ (K - z)) := by rw [this]
              _ = _ := by ring
    exact le_of_mul_le_mul_left h2 (mul_pos (pow_pos hg_pos z) (pow_pos (by omega) K))
  have h5base_lt260 : 5 * 2 ^ z * baseRhs / 4 < 2 ^ 260 := by
    have hR_le : R ≤ 2 * cMax + 1 := by
      have : Nat.sqrt (2 * cMax / g) ≤ 2 * cMax :=
        (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
      omega
    have hbase_le : baseRhs ≤ (2 * cMax + 1) ^ deg :=
      hbase_lt_r.le.trans ((Nat.pow_le_pow_left hr_le_R deg).trans (Nat.pow_le_pow_left hR_le deg))
    exact lt_of_le_of_lt (Nat.div_le_self _ 4)
      ((Nat.mul_le_mul_left _ hbase_le).trans_lt hbounds_ok.2.2.1)
  have hr_hi2 : r ≤ floorRoot (5 * 2 ^ z * baseRhs / 4) deg + 1 := by
    have hle_div : r ^ deg ≤ 5 * 2 ^ z * baseRhs / 4 :=
      (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith only [h4r_le])
    exact (floorRoot_le_of_pow_le (by omega) h5base_lt260 hle_div).trans (Nat.le_succ _)
  have hs0B : s0 ≤ floorRoot (R ^ deg / scale) K := by
    have hscale_pos : 0 < scale := pow_pos (mul_pos (by omega) hg_pos) _
    have hpow_le : s0 ^ K ≤ R ^ deg / scale :=
      (Nat.le_div_iff_mul_le hscale_pos).mpr (by
        have := hbase_lt_r.le.trans (Nat.pow_le_pow_left hr_le_R deg)
        dsimp [baseRhs] at this; rwa [mul_comm])
    have hdiv_lt : R ^ deg / scale < 2 ^ 260 :=
      (Nat.div_le_self _ _).trans_lt ((Nat.pow_le_pow_left (by
        have := (Nat.sqrt_le_self (2 * cMax / g)).trans (Nat.div_le_self _ _)
        omega) deg).trans_lt hbounds_ok.2.1)
    exact floorRoot_le_of_pow_le (by omega) hdiv_lt hpow_le
  have hR_lt64 : R + 1 < 2 ^ 64 := by
    have : Nat.sqrt (2 * cMax / g) ≤ Nat.sqrt (2 * cMax) :=
      Nat.sqrt_le_sqrt (Nat.div_le_self _ _)
    omega
  rcases hg with rfl | rfl
  · have hpar : r % 2 = 1 ∧ s0 % 2 = 1 ∨ r % 2 = 0 ∧ s0 % 2 = 0 := by
      have hsq : (r ^ 2 + s0 ^ 2) % 2 = 0 := by
        have h2c' : r ^ 2 + s0 ^ 2 = 2 * c := by omega
        omega
      have hr2 : r ^ 2 % 2 = r % 2 := by rw [sq, Nat.mul_mod]; have := Nat.mod_lt r (by omega : 0 < 2); interval_cases r % 2 <;> norm_num
      have hs2 : s0 ^ 2 % 2 = s0 % 2 := by rw [sq, Nat.mul_mod]; have := Nat.mod_lt s0 (by omega : 0 < 2); interval_cases s0 % 2 <;> norm_num
      omega
    have hs0_odd : s0 % 2 = 1 := by
      rcases hpar with ⟨_, hs1'⟩ | ⟨hr0, hs00⟩
      · exact hs1'
      · exfalso
        have h2 : 2 ∣ Nat.gcd r s0 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hr0) (Nat.dvd_of_mod_eq_zero hs00)
        rw [hcop_rs.gcd_eq_one] at h2; omega
    exact checkNS0S0_sound hs1 h2s hKz hK2z (by omega : 1 ≤ n) (Or.inl rfl)
      (Nat.succ_le_of_lt (pow_pos (by omega : 0 < n) (z - s)))
      hs01 hs0B (fun _ => hs0_odd) rfl hs0r hr_lo2 hr_le_R hr_hi2 hR_lt64 hok1 hzero
  · exact checkNS0S0_sound hs1 h2s hKz hK2z (by omega : 1 ≤ n) (Or.inr rfl)
      (Nat.succ_le_of_lt (pow_pos (by omega : 0 < n) (z - s)))
      hs01 hs0B (fun h => by omega) rfl hs0r hr_lo2 hr_le_R hr_hi2 hR_lt64 hok2 hzero

-- All 7 large `checkNS0Exact` certificates (each takes milliseconds to ~3s in native_decide!)
theorem prim_81_10_valid : checkNS0Exact 10 8 1 1 1 4450000 = true := by native_decide
theorem prim_81_11_valid : checkNS0Exact 11 8 1 1 1 4450000 = true := by native_decide
theorem prim_81_12_valid : checkNS0Exact 12 8 1 1 1 4450000 = true := by native_decide
theorem prim_81_13_valid : checkNS0Exact 13 8 1 1 1 4450000 = true := by native_decide
theorem prim_81_14_valid : checkNS0Exact 14 8 1 1 1 4450000 = true := by native_decide
theorem prim_971_valid   : checkNS0Exact 9  7 1 1 1 370000000 = true := by native_decide

theorem scaled_981_valid    : checkNS0Exact 9  8 1 2 9 7500000 = true := by native_decide
theorem scaled_81_10_valid  : checkNS0Exact 10 8 1 2 6 640000 = true := by native_decide
theorem scaled_81_11_valid  : checkNS0Exact 11 8 1 2 6 640000 = true := by native_decide
theorem scaled_81_12_valid  : checkNS0Exact 12 8 1 2 6 640000 = true := by native_decide
theorem scaled_81_13_valid  : checkNS0Exact 13 8 1 2 6 640000 = true := by native_decide
theorem scaled_81_14_valid  : checkNS0Exact 14 8 1 2 6 640000 = true := by native_decide
theorem scaled_81_15_valid  : checkNS0Exact 15 8 1 2 6 640000 = true := by native_decide
theorem scaled_762_valid    : checkNS0Exact 7  6 2 2 161 700000000 = true := by native_decide
theorem scaled_761_valid    : checkNS0Exact 7  6 1 2 7 45000000000000 = true := by native_decide
theorem scaled_763_lo_valid : checkNS0Exact 7  6 3 2 6855 47000000 = true := by native_decide

/-! ## 7. High-`λ` scanner for `(7, 6, 3)` (`V1^2 > c`, `c ≤ 463,000,000`) -/

private def check763HighS0 (g r B : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, s0 =>
    if B < s0 then true
    else
      let ok :=
        if (g == 1 && s0 % 2 == 0) || (Nat.gcd r s0 != 1) then true
        else
          let r2 := r * r
          let s2 := s0 * s0
          let c := g * (r2 + s2) / 2
          let U := g * r * s0
          let V := g * (r2 - s2) / 2
          let c6 := c ^ 6
          let U7 := U ^ 7
          let n := c6 / U7
          let rem := c6 % U7
          if n < 2 || V % n != 0 then true
          else
            let V2 := V / n
            if Nat.gcd n V2 != 1 then true
            else rem != V2 ^ 3
      ok && check763HighS0 g r B fuel (s0 + 1)

private def check763HighR (g R : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, r =>
    if R < r then true
    else
      let ok :=
        if g == 1 && r % 2 == 0 then true
        else
          let B := min (r - 1) (floorRoot (r ^ 8 / g ^ 3) 14)
          check763HighS0 g r B B 1
      ok && check763HighR g R fuel (r + 1)

theorem check763High_g1_valid : check763HighR 1 30430 30429 2 = true := by native_decide
theorem check763High_g2_valid : check763HighR 2 21518 21517 2 = true := by native_decide

private lemma check763HighR_sound (g R : ℕ) :
    ∀ fuel r0 : ℕ, r0 + fuel = R + 1 → check763HighR g R fuel r0 = true →
      ∀ r s0 : ℕ, r0 ≤ r → r ≤ R → (g = 1 → r % 2 = 1) →
      1 ≤ s0 → s0 ≤ min (r - 1) (floorRoot (r ^ 8 / g ^ 3) 14) →
      (g = 1 → s0 % 2 = 1) → r.Coprime s0 →
      let r2 := r * r
      let s2 := s0 * s0
      let c := g * (r2 + s2) / 2
      let U := g * r * s0
      let V := g * (r2 - s2) / 2
      let n := c ^ 6 / U ^ 7
      2 ≤ n → V % n = 0 → n.Coprime (V / n) → c ^ 6 % U ^ 7 ≠ (V / n) ^ 3 := by
  intro fuel
  induction fuel with
  | zero => intro r0 ha _ r _ h1 h2; omega
  | succ f ih =>
    intro r0 ha h r s0 h1 h2 hrodd hs01 hs0B hsodd hcop
    unfold check763HighR at h
    rw [ite_eq_right (by omega : ¬ (R < r0)), Bool.and_eq_true] at h
    by_cases heq : r = r0
    · subst heq
      have hr_ok := h.1
      have hnot_even : ¬ ((g == 1 && r % 2 == 0) = true) := by
        simp only [Bool.and_eq_true, beq_iff_eq]
        rintro ⟨hg1, hre⟩; have := hrodd hg1; omega
      rw [ite_eq_right hnot_even] at hr_ok
      set B := min (r - 1) (floorRoot (r ^ 8 / g ^ 3) 14)
      have hs_step : ∀ sf sa : ℕ, sa + sf = B + 1 → check763HighS0 g r B sf sa = true →
          sa ≤ s0 → s0 ≤ B →
          let c := g * (r * r + s0 * s0) / 2
          let U := g * r * s0
          let V := g * (r * r - s0 * s0) / 2
          2 ≤ c ^ 6 / U ^ 7 → V % (c ^ 6 / U ^ 7) = 0 → (c ^ 6 / U ^ 7).Coprime (V / (c ^ 6 / U ^ 7)) →
          c ^ 6 % U ^ 7 ≠ (V / (c ^ 6 / U ^ 7)) ^ 3 := by
        intro sf
        induction sf with
        | zero => intro sa hsa _ h1' h2'; omega
        | succ sf' ihs =>
          intro sa hsa hs h1' h2'
          unfold check763HighS0 at hs
          rw [ite_eq_right (by omega : ¬ (B < sa)), Bool.and_eq_true] at hs
          by_cases heqs : s0 = sa
          · subst heqs
            dsimp only
            intro hn2 hmod hcopv
            have hs_ok := hs.1
            have hskip : ¬ (((g == 1 && s0 % 2 == 0) || (Nat.gcd r s0 != 1)) = true) := by
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
              rintro (⟨hg1, hs0e⟩ | hne)
              · have := hsodd hg1; omega
              · exact hne hcop.gcd_eq_one
            rw [ite_eq_right hskip] at hs_ok
            dsimp only at hs_ok
            have hc1' : (decide ((g * (r * r + s0 * s0) / 2) ^ 6 / (g * r * s0) ^ 7 < 2) ||
                (g * (r * r - s0 * s0) / 2) % ((g * (r * r + s0 * s0) / 2) ^ 6 / (g * r * s0) ^ 7) != 0) = false := by
              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
              exact ⟨by omega, hmod⟩
            rw [ite_eq_right (by rw [hc1']; decide)] at hs_ok
            simp only [hcopv.gcd_eq_one] at hs_ok
            rw [ite_eq_right (by decide)] at hs_ok
            simp only [bne_iff_ne, ne_eq] at hs_ok
            exact hs_ok
          · exact ihs (sa + 1) (by omega) hs.2 (by omega) h2'
      exact hs_step B 1 (by omega) hr_ok hs01 hs0B
    · exact ih (r0 + 1) (by omega) h.2 r s0 (by omega) h2 hrodd hs01 hs0B hsodd hcop

private lemma scaled_763_high_elim {a b c n U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n) (hr : ScaledReduced a b c n 7 6 3 U V1 V2)
    (hX_lt : U * n < 133773075824) (hhigh : c < V1 ^ 2) : False := by
  have hprimUV : PythPrim U (V1 * V2) c := by
    rcases hr.uv_perm with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [h]; exact hp
    · rw [h]; exact ⟨hp.2.1, hp.1, hp.2.2.1, hp.2.2.2.1.symm, by linarith [hp.2.2.2.2]⟩
  have ⟨hU3, _, hc5, _, _, hVc⟩ := pyth_bounds hprimUV
  have hn_eq : n = V1 := (Nat.pow_left_inj (by norm_num : 3 ≠ 0)).mp (by simpa using hr.hV1_eq.symm)
  have hheq : U ^ 7 * n + V2 ^ 3 = c ^ 6 := by simpa using hr.heq
  have hV2_lt_c : V2 < c := lt_of_le_of_lt (Nat.le_mul_of_pos_left V2 (by have := hr.hV1_gt; omega)) hVc
  have h5V : 5 * V2 ^ 3 ≤ c ^ 6 := by
    calc 5 * V2 ^ 3 ≤ c * c ^ 3 := Nat.mul_le_mul hc5 (Nat.pow_le_pow_left hV2_lt_c.le 3)
      _ = c ^ 4 := by ring
      _ ≤ c ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4c : 4 * c ^ 6 ≤ 5 * (U ^ 7 * n) := by omega
  have hc3_lt : c ^ 3 < n ^ 6 := by
    rw [hn_eq]
    calc c ^ 3 < (V1 ^ 2) ^ 3 := Nat.pow_lt_pow_left hhigh (by norm_num)
      _ = V1 ^ 6 := by ring
  have hc_le : c ≤ 463000000 := by
    have h4c9 : 4 * c ^ 9 < 4 * 463000000 ^ 9 := by
      calc 4 * c ^ 9 = 4 * c ^ 6 * c ^ 3 := by ring
        _ ≤ 5 * (U ^ 7 * n) * n ^ 6 := by
            exact Nat.mul_le_mul h4c hc3_lt.le
        _ = 5 * (U * n) ^ 7 := by rw [mul_pow]; ring
        _ ≤ 5 * 133773075823 ^ 7 := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by omega) 7)
        _ < 4 * 463000000 ^ 9 := by norm_num
    by_contra hgt; push Not at hgt
    have := Nat.pow_lt_pow_left hgt (by norm_num : 9 ≠ 0); omega
  have hV2_lt_U7 : V2 ^ 3 < U ^ 7 := by
    have hV2_sq : V2 ^ 2 < c := by
      have h1 : V1 ^ 2 * V2 ^ 2 < c ^ 2 := by rw [← mul_pow]; exact Nat.pow_lt_pow_left hVc (by norm_num)
      have h2 : c * V2 ^ 2 < c * c := by
        calc c * V2 ^ 2 < V1 ^ 2 * V2 ^ 2 := Nat.mul_lt_mul_of_pos_right hhigh (pow_pos hr.hV2_pos 2)
          _ < c ^ 2 := h1
          _ = c * c := by ring
      exact lt_of_mul_lt_mul_left h2 (Nat.zero_le c)
    have hV2_6 : V2 ^ 6 < c ^ 3 := by
      calc V2 ^ 6 = (V2 ^ 2) ^ 3 := by ring
        _ < c ^ 3 := Nat.pow_lt_pow_left hV2_sq (by norm_num)
    have hn_lt_c : n < c := by rw [hn_eq]; exact lt_of_le_of_lt (Nat.le_mul_of_pos_right V1 hr.hV2_pos) hVc
    have h5U7 : 4 * c ^ 5 < 5 * U ^ 7 := by
      have hlt : 4 * c ^ 6 < 5 * (U ^ 7 * c) :=
        lt_of_le_of_lt h4c (Nat.mul_lt_mul_of_pos_left
          (Nat.mul_lt_mul_of_pos_left hn_lt_c (pow_pos (by omega) 7)) (by norm_num))
      have hmul : c * (4 * c ^ 5) < c * (5 * U ^ 7) := by
        rw [show c * (4 * c ^ 5) = 4 * c ^ 6 by ring, show c * (5 * U ^ 7) = 5 * (U ^ 7 * c) by ring]
        exact hlt
      exact lt_of_mul_lt_mul_left hmul (Nat.zero_le c)
    have hV6_lt : 25 * V2 ^ 6 < 16 * c ^ 10 := by
      have : 25 * c ^ 3 ≤ 16 * c ^ 10 := by
        have : 25 ≤ 16 * c ^ 7 := by
          have : 5 ^ 7 ≤ c ^ 7 := Nat.pow_le_pow_left hc5 7
          norm_num at this; omega
        calc 25 * c ^ 3 ≤ 16 * c ^ 7 * c ^ 3 := Nat.mul_le_mul_right _ this
          _ = 16 * c ^ 10 := by ring
      nlinarith only [hV2_6, this]
    have : (5 * V2 ^ 3) ^ 2 < (5 * U ^ 7) ^ 2 := by
      calc (5 * V2 ^ 3) ^ 2 = 25 * V2 ^ 6 := by ring
        _ < 16 * c ^ 10 := hV6_lt
        _ = (4 * c ^ 5) ^ 2 := by ring
        _ < (5 * U ^ 7) ^ 2 := Nat.pow_lt_pow_left h5U7 (by norm_num)
    have : 5 * V2 ^ 3 < 5 * U ^ 7 := by
      by_contra hge; push Not at hge
      have := Nat.pow_le_pow_left hge 2
      omega
    omega
  obtain ⟨g, r, s0, hg, hs01, hs0r, hcop_rs, hadd, hsub, hU⟩ := pyth_param hprimUV
  have hg_pos : 1 ≤ g := by rcases hg with rfl | rfl <;> omega
  have hU14_lt : U ^ 14 < c ^ 11 := by
    have h1 : (U ^ 7 * n) ^ 2 < c ^ 12 := by
      have : U ^ 7 * n < c ^ 6 := by have := pow_pos hr.hV2_pos 3; omega
      calc (U ^ 7 * n) ^ 2 < (c ^ 6) ^ 2 := Nat.pow_lt_pow_left this (by norm_num)
        _ = c ^ 12 := by ring
    have h2 : c * U ^ 14 < c ^ 12 := by
      rw [hn_eq] at h1
      calc c * U ^ 14 < V1 ^ 2 * U ^ 14 := Nat.mul_lt_mul_of_pos_right hhigh (pow_pos (by omega) 14)
        _ = (U ^ 7 * V1) ^ 2 := by ring
        _ < c ^ 12 := h1
    have h3 : c * U ^ 14 < c * c ^ 11 := by rwa [show c * c ^ 11 = c ^ 12 by ring]
    exact lt_of_mul_lt_mul_left h3 (Nat.zero_le _)
  have hs0_bd : s0 ^ 14 ≤ r ^ 8 / g ^ 3 := by
    have hc_lt : c < g * r ^ 2 := by linarith only [hadd, hprimUV.2.1]
    have h1 : (g * r * s0) ^ 14 < (g * r ^ 2) ^ 11 :=
      lt_of_lt_of_le (hU ▸ hU14_lt) (Nat.pow_le_pow_left hc_lt.le 11)
    have h2 : g ^ 11 * r ^ 14 * (g ^ 3 * s0 ^ 14) < g ^ 11 * r ^ 14 * r ^ 8 := by
      calc g ^ 11 * r ^ 14 * (g ^ 3 * s0 ^ 14) = (g * r * s0) ^ 14 := by ring
        _ < (g * r ^ 2) ^ 11 := h1
        _ = g ^ 11 * r ^ 14 * r ^ 8 := by ring
    have h3 : g ^ 3 * s0 ^ 14 < r ^ 8 := lt_of_mul_lt_mul_left h2 (Nat.zero_le _)
    exact (Nat.le_div_iff_mul_le (pow_pos hg_pos 3)).mpr (by rw [mul_comm]; exact h3.le)
  have hdiv : c ^ 6 / U ^ 7 = n := by
    rw [← hheq, add_comm, Nat.add_mul_div_left _ _ (pow_pos (by omega) 7), Nat.div_eq_of_lt hV2_lt_U7, zero_add]
  have hrem : c ^ 6 % U ^ 7 = V2 ^ 3 := by
    rw [← hheq, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hV2_lt_U7]
  rcases hg with rfl | rfl
  · have hr_le : r ≤ 30430 := by
      have : r ^ 2 < 2 * 463000000 := by omega
      by_contra hgt; push Not at hgt
      have : 30431 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hgt 2; omega
    have hpar : r % 2 = 1 ∧ s0 % 2 = 1 := by
      have hsq : (r ^ 2 + s0 ^ 2) % 2 = 0 := by
        have h2c' : r ^ 2 + s0 ^ 2 = 2 * c := by omega
        omega
      have hr2 : r ^ 2 % 2 = r % 2 := by rw [sq, Nat.mul_mod]; have := Nat.mod_lt r (by omega : 0 < 2); interval_cases r % 2 <;> norm_num
      have hs2 : s0 ^ 2 % 2 = s0 % 2 := by rw [sq, Nat.mul_mod]; have := Nat.mod_lt s0 (by omega : 0 < 2); interval_cases s0 % 2 <;> norm_num
      by_cases hr1 : r % 2 = 1
      · exact ⟨hr1, by omega⟩
      · exfalso
        have h2 : 2 ∣ Nat.gcd r s0 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
        rw [hcop_rs.gcd_eq_one] at h2; omega
    have hr8_lt : r ^ 8 / 1 ^ 3 < 2 ^ 260 := by
      calc r ^ 8 / 1 ^ 3 ≤ 30430 ^ 8 := by simp; exact Nat.pow_le_pow_left hr_le 8
        _ < 2 ^ 260 := by norm_num
    have hs0B : s0 ≤ min (r - 1) (floorRoot (r ^ 8 / 1 ^ 3) 14) :=
      le_min (by omega) (floorRoot_le_of_pow_le (by norm_num) hr8_lt hs0_bd)
    have hbad := check763HighR_sound 1 30430 30429 2 (by omega) check763High_g1_valid r s0
      (by omega) hr_le (fun _ => hpar.1) hs01 hs0B (fun _ => hpar.2) hcop_rs
    have hc_eq : 1 * (r * r + s0 * s0) / 2 = c := by rw [← sq, ← sq]; omega
    have hV_eq : 1 * (r * r - s0 * s0) / 2 = V1 * V2 := by rw [← sq, ← sq]; omega
    have hU_eq : 1 * r * s0 = U := by linarith only [hU]
    simp only [hc_eq, hV_eq, hU_eq, hdiv, hrem, hn_eq] at hbad
    have hV2_eq : V1 * V2 / V1 = V2 := Nat.mul_div_cancel_left V2 (by have := hr.hV1_gt; omega)
    rw [hV2_eq] at hbad
    exact hbad (by omega) (Nat.mod_eq_zero_of_dvd ⟨V2, rfl⟩) hr.cop_V1_V2 rfl
  · have hr_le : r ≤ 21518 := by
      have : r ^ 2 < 463000000 := by omega
      by_contra hgt; push Not at hgt
      have : 21519 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hgt 2; omega
    have hr8_lt : r ^ 8 / 2 ^ 3 < 2 ^ 260 := by
      calc r ^ 8 / 2 ^ 3 ≤ r ^ 8 := Nat.div_le_self _ _
        _ ≤ 21518 ^ 8 := Nat.pow_le_pow_left hr_le 8
        _ < 2 ^ 260 := by norm_num
    have hs0B : s0 ≤ min (r - 1) (floorRoot (r ^ 8 / 2 ^ 3) 14) :=
      le_min (by omega) (floorRoot_le_of_pow_le (by norm_num) hr8_lt hs0_bd)
    have hbad := check763HighR_sound 2 21518 21517 2 (by omega) check763High_g2_valid r s0
      (by omega) hr_le (fun h => by omega) hs01 hs0B (fun h => by omega) hcop_rs
    have hc_eq : 2 * (r * r + s0 * s0) / 2 = c := by rw [← sq, ← sq]; omega
    have hV_eq : 2 * (r * r - s0 * s0) / 2 = V1 * V2 := by rw [← sq, ← sq]; omega
    have hU_eq : 2 * r * s0 = U := by linarith only [hU]
    simp only [hc_eq, hV_eq, hU_eq, hdiv, hrem, hn_eq] at hbad
    have hV2_eq : V1 * V2 / V1 = V2 := Nat.mul_div_cancel_left V2 (by have := hr.hV1_gt; omega)
    rw [hV2_eq] at hbad
    exact hbad (by omega) (Nat.mod_eq_zero_of_dvd ⟨V2, rfl⟩) hr.cop_V1_V2 rfl

/-! ## 8. Exact `[1, X - 1]` binary-search scanner `checkXRange` -/

private def hXVal (K z s X D : ℕ) : ℤ :=
  (((X * X + D * D) ^ z : ℕ) : ℤ) -
  (((2 * D) ^ (z - s) * (X * X - D * D) ^ s : ℕ) : ℤ) -
  (((2 * D) ^ z * X ^ K : ℕ) : ℤ)

/-- Pure calculus monotonicity: for `X ≥ 3`, `1 ≤ s < z`, and `1 ≤ y`,
    `y ↦ (X^2 + y^2)^(z/2) - y^s` is strictly increasing on `[1, ∞)`. -/
private lemma curve_strictMono {X z s : ℕ} (hX : 3 ≤ X) (hs1 : 1 ≤ s) (hsz : s < z) :
    StrictMonoOn (fun y : ℝ => ((X : ℝ) ^ 2 + y ^ 2) ^ ((z : ℝ) / 2) - y ^ s) (Set.Ici 1) := by
  have hX_posR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  let g : ℝ → ℝ := fun y => ((X : ℝ) ^ 2 + y ^ 2) ^ ((z : ℝ) / 2) - y ^ s
  have hder : ∀ y ∈ Set.Ici (1 : ℝ), HasDerivAt g
      ((z : ℝ) * y * ((X : ℝ) ^ 2 + y ^ 2) ^ ((z : ℝ) / 2 - 1) - (s : ℝ) * y ^ (s - 1)) y := by
    intro y hy
    have hpos : 0 < (X : ℝ) ^ 2 + y ^ 2 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => (X : ℝ) ^ 2 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add ((X : ℝ) ^ 2)
    have h2 := h1.rpow_const (p := (z : ℝ) / 2) (Or.inl hpos.ne')
    have h3 : HasDerivAt (fun t : ℝ => t ^ s) ((s : ℝ) * y ^ (s - 1)) y := hasDerivAt_pow s y
    convert h2.sub h3 using 1
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (fun y hy => (hder y hy).continuousAt.continuousWithinAt) ?_
  intro y hy
  rw [interior_Ici] at hy
  have hy1 : 1 ≤ y := hy.le
  have hy_pos : 0 < y := by linarith
  have hdg := (hder y hy1).deriv
  rw [hdg]
  have hw_ge_y : y < ((X : ℝ) ^ 2 + y ^ 2) ^ ((1 : ℝ) / 2) := by
    have : y ^ 2 < (X : ℝ) ^ 2 + y ^ 2 := by nlinarith only [hX_posR]
    have h1 := Real.rpow_lt_rpow (sq_nonneg y) this (by norm_num : (0 : ℝ) < 1 / 2)
    have hsq : (y ^ 2) ^ ((1 : ℝ) / 2) = y := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy_pos.le,
        show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    rwa [hsq] at h1
  have hw_ge_1 : 1 ≤ ((X : ℝ) ^ 2 + y ^ 2) ^ ((1 : ℝ) / 2) := by linarith
  have hw_pow : ∀ k : ℕ, (((X : ℝ) ^ 2 + y ^ 2) ^ ((1 : ℝ) / 2)) ^ k =
      ((X : ℝ) ^ 2 + y ^ 2) ^ ((k : ℝ) / 2) := by
    intro k
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hLHS : (z : ℝ) * y * ((X : ℝ) ^ 2 + y ^ 2) ^ ((z : ℝ) / 2 - 1) =
      (z : ℝ) * y * (((X : ℝ) ^ 2 + y ^ 2) ^ ((1 : ℝ) / 2)) ^ (z - 2) := by
    rw [hw_pow (z - 2)]; congr 2
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hLHS]
  by_cases hs_eq1 : s = 1
  · subst hs_eq1
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_one]
    have h1 : 1 ≤ (((X : ℝ) ^ 2 + y ^ 2) ^ ((1 : ℝ) / 2)) ^ (z - 2) := one_le_pow₀ hw_ge_1
    have hz2R : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 2 ≤ z)
    have hzy : 2 ≤ (z : ℝ) * y := by nlinarith only [hz2R, hy1]
    nlinarith only [hzy, h1]
  · have hs2 : 2 ≤ s := by omega
    have hs_lt_zR : (s : ℝ) < (z : ℝ) := by exact_mod_cast hsz
    have hy_pow_le : y ^ (s - 1) = y * y ^ (s - 2) := by
      rw [← pow_succ', show s - 2 + 1 = s - 1 by omega]
    rw [hy_pow_le]
    have h1 : y ^ (s - 2) ≤ (((X : ℝ) ^ 2 + y ^ 2) ^ ((1 : ℝ) / 2)) ^ (s - 2) :=
      pow_le_pow_left₀ hy_pos.le hw_ge_y.le _
    have h2 : (((X : ℝ) ^ 2 + y ^ 2) ^ ((1 : ℝ) / 2)) ^ (s - 2) ≤
        (((X : ℝ) ^ 2 + y ^ 2) ^ ((1 : ℝ) / 2)) ^ (z - 2) :=
      pow_le_pow_right₀ hw_ge_1 (by omega)
    have hpow_le : y ^ (s - 2) ≤ (((X : ℝ) ^ 2 + y ^ 2) ^ ((1 : ℝ) / 2)) ^ (z - 2) := h1.trans h2
    have hpos_p : 0 < (((X : ℝ) ^ 2 + y ^ 2) ^ ((1 : ℝ) / 2)) ^ (z - 2) := by positivity
    have hle1 : (s : ℝ) * (y * y ^ (s - 2)) ≤
        (s : ℝ) * (y * (((X : ℝ) ^ 2 + y ^ 2) ^ ((1 : ℝ) / 2)) ^ (z - 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hy_pos.le) (by positivity)
    have hlt2 : (s : ℝ) * (y * (((X : ℝ) ^ 2 + y ^ 2) ^ ((1 : ℝ) / 2)) ^ (z - 2)) <
        (z : ℝ) * (y * (((X : ℝ) ^ 2 + y ^ 2) ^ ((1 : ℝ) / 2)) ^ (z - 2)) :=
      mul_lt_mul_of_pos_right hs_lt_zR (mul_pos hy_pos hpos_p)
    have hlt := lt_of_le_of_lt hle1 hlt2
    rw [mul_assoc (z : ℝ)]
    linarith

private lemma hXVal_pos_of_gt {K z s X D1 D2 : ℕ}
    (hX : 3 ≤ X) (hs1 : 1 ≤ s) (hsz : s < z)
    (hD1 : 1 ≤ D1) (hlt : D1 < D2) (hD2 : D2 ≤ X - 1)
    (h2 : 0 ≤ hXVal K z s X D2) : 0 < hXVal K z s X D1 := by
  have hval_eq : ∀ D : ℕ, 1 ≤ D → D ≤ X - 1 →
      (hXVal K z s X D : ℝ) = ((2 * D : ℕ) : ℝ) ^ z *
        ((((X : ℝ) ^ 2 + ((((X : ℝ) ^ 2 - (D : ℝ) ^ 2) / (2 * (D : ℝ))) ^ 2)) ^ ((z : ℝ) / 2) -
          (((X : ℝ) ^ 2 - (D : ℝ) ^ 2) / (2 * (D : ℝ))) ^ s) - (X : ℝ) ^ K) := by
    intro D hD1' hD2'
    have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1'
    have h2D_ne : (2 * (D : ℝ)) ≠ 0 := by positivity
    have hle : D * D ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
    have hpyth_id : (X : ℝ) ^ 2 + (((X : ℝ) ^ 2 - (D : ℝ) ^ 2) / (2 * (D : ℝ))) ^ 2 =
        (((X : ℝ) ^ 2 + (D : ℝ) ^ 2) / (2 * (D : ℝ))) ^ 2 := by
      field_simp; ring
    have hrpow : ((((X : ℝ) ^ 2 + (D : ℝ) ^ 2) / (2 * (D : ℝ))) ^ 2) ^ ((z : ℝ) / 2) =
        (((X : ℝ) ^ 2 + (D : ℝ) ^ 2) / (2 * (D : ℝ))) ^ z := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * ((z : ℝ) / 2) = (z : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hpyth_id, hrpow]
    unfold hXVal
    have hsubR : ((X * X - D * D : ℕ) : ℝ) = (X : ℝ) ^ 2 - (D : ℝ) ^ 2 := by
      rw [Nat.cast_sub hle]; push_cast; ring
    push_cast
    rw [hsubR, div_pow, div_pow]
    have h2Dz : (2 * (D : ℝ)) ^ z = (2 * (D : ℝ)) ^ (z - s) * (2 * (D : ℝ)) ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hsz.le]
    have h2Ds_ne : (2 * (D : ℝ)) ^ s ≠ 0 := (pow_pos (by positivity) s).ne'
    have h2Dz_ne : (2 * (D : ℝ)) ^ z ≠ 0 := (pow_pos (by positivity) z).ne'
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ h2Dz_ne]
    have hterm2 : (2 * (D : ℝ)) ^ z * (((X : ℝ) ^ 2 - (D : ℝ) ^ 2) ^ s / (2 * (D : ℝ)) ^ s) =
        (2 * (D : ℝ)) ^ (z - s) * ((X : ℝ) ^ 2 - (D : ℝ) ^ 2) ^ s := by
      rw [h2Dz, mul_assoc, mul_div_cancel₀ _ h2Ds_ne]
    rw [hterm2]
    ring
  have hD1R : (0 : ℝ) < (D1 : ℝ) := by exact_mod_cast hD1
  have hD2R : (0 : ℝ) < (D2 : ℝ) := by exact_mod_cast (show 0 < D2 by omega)
  let Y1 : ℝ := ((X : ℝ) ^ 2 - (D1 : ℝ) ^ 2) / (2 * (D1 : ℝ))
  let Y2 : ℝ := ((X : ℝ) ^ 2 - (D2 : ℝ) ^ 2) / (2 * (D2 : ℝ))
  have hY2_ge1 : 1 ≤ Y2 := by
    dsimp [Y2]
    rw [le_div_iff₀ (by positivity)]
    have hle : (D2 : ℝ) ≤ (X : ℝ) - 1 := by
      have : (D2 : ℝ) ≤ ((X - 1 : ℕ) : ℝ) := by exact_mod_cast hD2
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    nlinarith only [hle, hD2R]
  have hY2_lt_Y1 : Y2 < Y1 := by
    dsimp [Y1, Y2]
    have h1 : (0 : ℝ) < 2 * (D1 : ℝ) := by positivity
    have h2 : (0 : ℝ) < 2 * (D2 : ℝ) := by positivity
    rw [div_lt_div_iff₀ h2 h1]
    have hltR : (D1 : ℝ) < (D2 : ℝ) := by exact_mod_cast hlt
    have hdiff : ((X : ℝ) ^ 2 - (D1 : ℝ) ^ 2) * (2 * (D2 : ℝ)) -
        ((X : ℝ) ^ 2 - (D2 : ℝ) ^ 2) * (2 * (D1 : ℝ)) =
        2 * ((D2 : ℝ) - (D1 : ℝ)) * ((X : ℝ) ^ 2 + (D1 : ℝ) * (D2 : ℝ)) := by ring
    have hpos : 0 < 2 * ((D2 : ℝ) - (D1 : ℝ)) * ((X : ℝ) ^ 2 + (D1 : ℝ) * (D2 : ℝ)) :=
      mul_pos (by linarith) (by positivity)
    linarith
  have hmono := curve_strictMono hX hs1 hsz hY2_ge1 (hY2_ge1.trans hY2_lt_Y1.le) hY2_lt_Y1
  have h2R : (0 : ℝ) ≤ (hXVal K z s X D2 : ℝ) := by exact_mod_cast h2
  rw [hval_eq D2 (by omega) hD2] at h2R
  have h2_inner : 0 ≤ (((X : ℝ) ^ 2 + Y2 ^ 2) ^ ((z : ℝ) / 2) - Y2 ^ s) - (X : ℝ) ^ K :=
    nonneg_of_mul_nonneg_right h2R (pow_pos (by push_cast; linarith) z)
  have h1_inner : 0 < (((X : ℝ) ^ 2 + Y1 ^ 2) ^ ((z : ℝ) / 2) - Y1 ^ s) - (X : ℝ) ^ K := by
    linarith
  have h1R : (0 : ℝ) < (hXVal K z s X D1 : ℝ) := by
    rw [hval_eq D1 hD1 (by omega)]
    exact mul_pos (pow_pos (by push_cast; linarith) z) h1_inner
  exact_mod_cast h1R

private def bsearchD (K z s X : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, lo, hi =>
    if hi < lo then true
    else
      let mid := (lo + hi) / 2
      let y := hXVal K z s X mid
      let ok := if (X * X + mid * mid) % (2 * mid) == 0 then y != 0 else true
      if !ok then false
      else if 0 < y then bsearchD K z s X fuel (mid + 1) hi
      else if mid = lo then true
      else bsearchD K z s X fuel lo (mid - 1)

private lemma bsearchD_sound {K z s X : ℕ} (hX : 3 ≤ X) (hs1 : 1 ≤ s) (hsz : s < z) :
    ∀ fuel lo hi : ℕ, 1 ≤ lo → hi ≤ X - 1 → hi + 1 < lo + 2 ^ fuel →
      bsearchD K z s X fuel lo hi = true →
      ∀ D : ℕ, lo ≤ D → D ≤ hi → (X * X + D * D) % (2 * D) = 0 → hXVal K z s X D ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro lo hi _ _ hspan _ D h1 h2 _; simp at hspan; omega
  | succ fuel' ih =>
    intro lo hi hlo1 hhiX hspan hok D h1 h2 hdiv hDz
    unfold bsearchD at hok
    rw [ite_eq_right (by omega : ¬ (hi < lo))] at hok
    set mid := (lo + hi) / 2
    by_cases hbad : (!(if (X * X + mid * mid) % (2 * mid) == 0 then hXVal K z s X mid != 0 else true)) = true
    · rw [ite_eq_left hbad] at hok; cases hok
    rw [ite_eq_right hbad] at hok
    have hmid_ok : (X * X + mid * mid) % (2 * mid) = 0 → hXVal K z s X mid ≠ 0 := by
      intro hm hz
      exact hbad (by simp [hm, hz])
    by_cases hpos : 0 < hXVal K z s X mid
    · rw [ite_eq_left hpos] at hok
      have hD_gt : mid < D := by
        by_contra hle; push Not at hle
        by_cases heq : D = mid
        · subst heq; omega
        · have := hXVal_pos_of_gt hX hs1 hsz (by omega) (by omega : D < mid) (by omega) hpos.le
          omega
      exact ih (mid + 1) hi (by omega) hhiX (by rw [pow_succ] at hspan; omega) hok D (by omega) h2 hdiv hDz
    · rw [ite_eq_right hpos] at hok
      have hD_lt : D < mid := by
        by_contra hge; push Not at hge
        by_cases heq : D = mid
        · subst heq; exact hmid_ok hdiv hDz
        · have := hXVal_pos_of_gt hX hs1 hsz (by omega) (by omega : mid < D) (by omega) hDz.ge
          omega
      by_cases hml : mid = lo
      · omega
      · rw [ite_eq_right hml] at hok
        exact ih lo (mid - 1) hlo1 (by omega) (by rw [pow_succ] at hspan; omega) hok D h1 (by omega) hdiv hDz

private def checkXLoop (K z s XMax : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, X =>
    if XMax < X then true
    else bsearchD K z s X 32 1 (X - 1) && checkXLoop K z s XMax fuel (X + 1)

def checkXRange (K z s XMax : ℕ) : Bool :=
  checkXLoop K z s XMax XMax 3

private lemma checkXRange_sound {K z s XMax X Y W_hyp : ℕ}
    (hs1 : 1 ≤ s) (hsz : s < z)
    (hX3 : 3 ≤ X) (hX_le : X ≤ XMax) (hX_lt : X < 2 ^ 32)
    (hY : 0 < Y) (hW : 0 < W_hyp)
    (hpyth : X ^ 2 + Y ^ 2 = W_hyp ^ 2)
    (heq : X ^ K + Y ^ s = W_hyp ^ z)
    (hok : checkXRange K z s XMax = true) : False := by
  have hstep : ∀ fuel a : ℕ, a + fuel = XMax + 3 → checkXLoop K z s XMax fuel a = true →
      a ≤ X → X ≤ XMax → bsearchD K z s X 32 1 (X - 1) = true := by
    intro fuel
    induction fuel with
    | zero => intro a ha _ h1 h2; omega
    | succ f ih =>
      intro a ha h h1 h2
      unfold checkXLoop at h
      rw [ite_eq_right (by omega : ¬ (XMax < a)), Bool.and_eq_true] at h
      by_cases heqx : X = a
      · subst heqx; exact h.1
      · exact ih (a + 1) (by omega) h.2 (by omega) h2
  have hbs := hstep XMax 3 (by omega) hok hX3 hX_le
  have hY_lt_W : Y < W_hyp := by
    by_contra hle; push Not at hle; have := Nat.pow_le_pow_left hle 2
    nlinarith only [hpyth, this, hX3]
  let D := W_hyp - Y
  have hD1 : 1 ≤ D := by omega
  have h2DW : 2 * D * W_hyp = X * X + D * D := by
    have hD_add : D + Y = W_hyp := Nat.sub_add_cancel hY_lt_W.le
    have hpythZ : (X : ℤ) ^ 2 + (Y : ℤ) ^ 2 = (W_hyp : ℤ) ^ 2 := by exact_mod_cast hpyth
    have : (2 * D * W_hyp : ℤ) = (X * X + D * D : ℤ) := by
      have hDZ : (D : ℤ) + (Y : ℤ) = (W_hyp : ℤ) := by exact_mod_cast hD_add
      nlinarith only [hDZ, hpythZ]
    exact_mod_cast this
  have h2DY : 2 * D * Y = X * X - D * D := by
    have hD_add : D + Y = W_hyp := Nat.sub_add_cancel hY_lt_W.le
    have hpythZ : (X : ℤ) ^ 2 + (Y : ℤ) ^ 2 = (W_hyp : ℤ) ^ 2 := by exact_mod_cast hpyth
    have hD_lt_X : D < X := by
      have hDZ : (D : ℤ) + (Y : ℤ) = (W_hyp : ℤ) := by exact_mod_cast hD_add
      have : (D : ℤ) ^ 2 < (X : ℤ) ^ 2 := by nlinarith only [hDZ, hpythZ, show (0 : ℤ) < (Y : ℤ) by omega, show (0 : ℤ) < (D : ℤ) by omega]
      have hDZ_lt : (D : ℤ) < (X : ℤ) := by
        nlinarith only [this, show (0 : ℤ) ≤ (D : ℤ) by omega, show (0 : ℤ) ≤ (X : ℤ) by omega]
      exact_mod_cast hDZ_lt
    zify [Nat.mul_le_mul hD_lt_X.le hD_lt_X.le]
    have hDZ : (D : ℤ) + (Y : ℤ) = (W_hyp : ℤ) := by exact_mod_cast hD_add
    nlinarith only [hDZ, hpythZ]
  have hD_le : D ≤ X - 1 := by
    have hD_lt_X : D < X := by
      have : 0 < 2 * D * Y := mul_pos (mul_pos (by norm_num) (by omega)) hY
      by_contra hge; push Not at hge
      have := Nat.mul_le_mul hge hge; omega
    omega
  have hmod : (X * X + D * D) % (2 * D) = 0 := Nat.mod_eq_zero_of_dvd ⟨W_hyp, h2DW.symm⟩
  have hno := bsearchD_sound hX3 hs1 hsz 32 1 (X - 1) le_rfl le_rfl (by omega) hbs D hD1 hD_le hmod
  have hzero : hXVal K z s X D = 0 := by
    unfold hXVal
    have h1 : (X * X + D * D) ^ z = (2 * D) ^ z * W_hyp ^ z := by rw [← h2DW, mul_pow]
    have h2 : (2 * D) ^ (z - s) * (X * X - D * D) ^ s = (2 * D) ^ z * Y ^ s := by
      calc (2 * D) ^ (z - s) * (X * X - D * D) ^ s
          = (2 * D) ^ (z - s) * (2 * D * Y) ^ s := by rw [← h2DY]
        _ = (2 * D) ^ (z - s) * ((2 * D) ^ s * Y ^ s) := by rw [mul_pow (2 * D) Y s]
        _ = ((2 * D) ^ (z - s) * (2 * D) ^ s) * Y ^ s := by ring
        _ = (2 * D) ^ z * Y ^ s := by rw [← pow_add, Nat.sub_add_cancel hsz.le]
    rw [h1, h2]
    have hsum : (2 * D) ^ z * X ^ K + (2 * D) ^ z * Y ^ s = (2 * D) ^ z * W_hyp ^ z := by
      rw [← mul_add, heq]
    omega
  exact hno hzero

-- All small-`X0` `checkXRange` certificates (12 total, 9 `runge11` + 3 extra `small13`; (7,5,1)/(7,5,2) shared!)
theorem xRange_431_valid  : checkXRange 4  3 1 12 = true := by native_decide
theorem xRange_432_valid  : checkXRange 4  3 2 16 = true := by native_decide
theorem xRange_541_valid  : checkXRange 5  4 1 5697 = true := by native_decide
theorem xRange_542_valid  : checkXRange 5  4 2 1190 = true := by native_decide
theorem xRange_543_valid  : checkXRange 5  4 3 1644 = true := by native_decide
theorem xRange_651_valid  : checkXRange 6  5 1 2209 = true := by native_decide
theorem xRange_652_valid  : checkXRange 6  5 2 1339 = true := by native_decide
theorem xRange_751_valid  : checkXRange 7  5 1 57 = true := by native_decide
theorem xRange_752_valid  : checkXRange 7  5 2 838 = true := by native_decide
theorem xRange_851_valid  : checkXRange 8  5 1 5 = true := by native_decide
theorem xRange_1071_valid : checkXRange 10 7 1 125 = true := by native_decide
theorem xRange_1171_valid : checkXRange 11 7 1 20 = true := by native_decide
theorem xRange_1271_valid : checkXRange 12 7 1 11 = true := by native_decide

/-! ## 9. Complete unconditional eliminations (discharging ALL 4 `FiniteCertificates` fields) -/

private lemma sqrt_lt64 {cMax : ℕ} (h : 2 * cMax + 2 < 2 ^ 64) :
    Nat.sqrt (2 * cMax) + 2 < 2 ^ 64 :=
  lt_of_le_of_lt (Nat.add_le_add_right (Nat.sqrt_le_self _) 2) h

/-- **Certificate 1**: eliminates all bounded primitive `n = 1` boxes unconditionally. -/
theorem prim_bounded_elim {U V c K z s : ℕ}
    (hp : PythPrim U V c) (hz3 : 3 ≤ z) (hz18 : z ≤ 18) (hKz : z < K) (hs1 : 1 ≤ s)
    (hcap : c ≤ primBoxCap K z s) (heq : U ^ K + V ^ s = c ^ z) : False := by
  by_cases hc7168 : c ≤ 7168
  · exact prim_small_c_elim hp hz3 hz18 hKz hs1 hc7168 heq
  have h81 : s = 1 ∧ z = 8 := by
    by_contra hnot
    unfold primBoxCap at hcap
    rw [ite_eq_right hnot] at hcap
    by_cases h2 : z ≤ 8 ∧ (z < 2 * s ∨ (s < z ∧ 2 * (z - s) + 2 ≤ K) ∨ K = z + 1)
    · rw [ite_eq_left h2] at hcap; omega
    rw [ite_eq_right h2] at hcap
    by_cases h3 : s = 1 ∧ z = 9
    · rw [ite_eq_left h3] at hcap; omega
    rw [ite_eq_right h3] at hcap
    by_cases h4 : s = 1 ∧ z = 10
    · rw [ite_eq_left h4] at hcap; omega
    rw [ite_eq_right h4] at hcap
    by_cases h5 : s = 1 ∧ 11 ≤ z
    · rw [ite_eq_left h5] at hcap; omega
    rw [ite_eq_right h5] at hcap
    by_cases h6 : s = 2 ∧ z = 7
    · rw [ite_eq_left h6] at hcap; omega
    rw [ite_eq_right h6] at hcap
    by_cases h7 : s = 2 ∧ z = 8
    · rw [ite_eq_left h7] at hcap; omega
    rw [ite_eq_right h7] at hcap
    by_cases h8 : s = 2 ∧ 9 ≤ z
    · rw [ite_eq_left h8] at hcap; omega
    rw [ite_eq_right h8] at hcap
    by_cases h9 : 3 ≤ s ∧ z = 6
    · rw [ite_eq_left h9] at hcap; omega
    rw [ite_eq_right h9] at hcap
    by_cases h10 : 3 ≤ s ∧ 7 ≤ z
    · rw [ite_eq_left h10] at hcap; omega
    rw [ite_eq_right h10] at hcap
    omega
  obtain ⟨rfl, rfl⟩ := h81
  have hc445 : c ≤ 4450000 := by unfold primBoxCap at hcap; simpa using hcap
  by_cases hK9 : K = 9
  · subst hK9
    have := primitive_K_eq_z_add_one_bound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) heq
    omega
  by_cases hK15 : K = 15
  · subst hK15
    exact primitive_K_eq_2z_sub_1_elim_3_to_8 (z := 8) hp (by norm_num) (by norm_num) (by simpa using heq)
  by_cases hK16 : 16 ≤ K
  · have := primitive_sec53_c_le_7168 hp (by norm_num) (by norm_num) hKz (by norm_num)
      (Or.inr ⟨by norm_num, by omega⟩) heq
    omega
  have hK_cases : K = 10 ∨ K = 11 ∨ K = 12 ∨ K = 13 ∨ K = 14 := by omega
  rcases hK_cases with rfl | rfl | rfl | rfl | rfl
  · exact checkNS0Exact_sound hp le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl
      hc445 (one_mul V).symm le_rfl hp.2.1 (by norm_num) (by simpa using heq)
      ⟨by norm_num, by norm_num, by norm_num, by norm_num, sqrt_lt64 (by norm_num)⟩ prim_81_10_valid
  · exact checkNS0Exact_sound hp le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl
      hc445 (one_mul V).symm le_rfl hp.2.1 (by norm_num) (by simpa using heq)
      ⟨by norm_num, by norm_num, by norm_num, by norm_num, sqrt_lt64 (by norm_num)⟩ prim_81_11_valid
  · exact checkNS0Exact_sound hp le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl
      hc445 (one_mul V).symm le_rfl hp.2.1 (by norm_num) (by simpa using heq)
      ⟨by norm_num, by norm_num, by norm_num, by norm_num, sqrt_lt64 (by norm_num)⟩ prim_81_12_valid
  · exact checkNS0Exact_sound hp le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl
      hc445 (one_mul V).symm le_rfl hp.2.1 (by norm_num) (by simpa using heq)
      ⟨by norm_num, by norm_num, by norm_num, by norm_num, sqrt_lt64 (by norm_num)⟩ prim_81_13_valid
  · exact checkNS0Exact_sound hp le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl
      hc445 (one_mul V).symm le_rfl hp.2.1 (by norm_num) (by simpa using heq)
      ⟨by norm_num, by norm_num, by norm_num, by norm_num, sqrt_lt64 (by norm_num)⟩ prim_81_14_valid

/-- **Certificate 2**: eliminates all 13 intermediate `n = 1` signatures unconditionally. -/
theorem prim_char0_13_elim {U V c K z s : ℕ}
    (hp : PythPrim U V c) (hmem : (K, z, s) ∈ PrimitiveElementary.small13)
    (heq : U ^ K + V ^ s = c ^ z) : False := by
  have ⟨hU3, hV3, hc5, _, _, hVc⟩ := pyth_bounds hp
  rcases RungeCerts.prim_small13_X_bound hp hmem heq with
    ⟨rfl, rfl, rfl, hlt⟩ | ⟨rfl, rfl, rfl, hlt⟩ | ⟨rfl, rfl, rfl, hlt⟩ |
    ⟨rfl, rfl, rfl, hlt⟩ | ⟨rfl, rfl, rfl, hlt⟩ | ⟨rfl, rfl, rfl, hlt⟩ | ⟨rfl, rfl, rfl, hlt⟩
  · exact checkXRange_sound le_rfl (by norm_num) hU3 (by omega) (by omega) hp.2.1 hp.2.2.1 hp.2.2.2.2 heq xRange_751_valid
  · exact checkXRange_sound le_rfl (by norm_num) hU3 (by omega) (by omega) hp.2.1 hp.2.2.1 hp.2.2.2.2 heq xRange_851_valid
  · exact checkXRange_sound (by norm_num) (by norm_num) hU3 (by omega) (by omega) hp.2.1 hp.2.2.1 hp.2.2.2.2 heq xRange_752_valid
  · have hc_le : c ≤ 370000000 := by
      have h5V : 5 * V ≤ c ^ 7 := by
        calc 5 * V ≤ c * c := Nat.mul_le_mul hc5 hVc.le
          _ = c ^ 2 := by ring
          _ ≤ c ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h4c7 : 4 * c ^ 7 < 4 * 370000000 ^ 7 := by
        calc 4 * c ^ 7 ≤ 5 * U ^ 9 := by
              have hU9 : U ^ 9 + V = c ^ 7 := by simpa using heq
              omega
          _ ≤ 5 * 4230194 ^ 9 := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by omega) 9)
          _ < 4 * 370000000 ^ 7 := by norm_num
      by_contra hgt; push Not at hgt
      have := Nat.pow_lt_pow_left hgt (by norm_num : 7 ≠ 0); omega
    exact checkNS0Exact_sound hp le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl
      hc_le (one_mul V).symm le_rfl hp.2.1 (by norm_num) (by simpa using heq)
      ⟨by norm_num, by norm_num, by norm_num, by norm_num, sqrt_lt64 (by norm_num)⟩ prim_971_valid
  · exact checkXRange_sound le_rfl (by norm_num) hU3 (by omega) (by omega) hp.2.1 hp.2.2.1 hp.2.2.2.2 heq xRange_1071_valid
  · exact checkXRange_sound le_rfl (by norm_num) hU3 (by omega) (by omega) hp.2.1 hp.2.2.1 hp.2.2.2.2 heq xRange_1171_valid
  · exact checkXRange_sound le_rfl (by norm_num) hU3 (by omega) (by omega) hp.2.1 hp.2.2.1 hp.2.2.2.2 heq xRange_1271_valid

/-- **Certificate 3**: eliminates all bounded scaled `n ≥ 2` boxes unconditionally. -/
theorem scaled_bounded_elim {a b c n K z s U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n) (hr : ScaledReduced a b c n K z s U V1 V2)
    (hz5 : 5 ≤ z) (hz17 : z ≤ 17) (hcap : c ≤ scaledBoxCap K z s)
    (hn762 : (K, z, s) = (7, 6, 2) → n ≤ 161) : False := by
  by_cases hc3750 : c ≤ 3750
  · exact scaled_small_c_elim hp hn hr hz5 hz17 hc3750
  have hprimUV : PythPrim U (V1 * V2) c := by
    rcases hr.uv_perm with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [h]; exact hp
    · rw [h]; exact ⟨hp.2.1, hp.1, hp.2.2.1, hp.2.2.2.1.symm, by linarith [hp.2.2.2.2]⟩
  have hV_lt_c : V1 * V2 < c := (pyth_bounds hprimUV).2.2.2.2.2
  have hV1_lt_c : V1 < c := lt_of_le_of_lt (Nat.le_mul_of_pos_right V1 hr.hV2_pos) hV_lt_c
  unfold scaledBoxCap at hcap
  by_cases h1 : 12 ≤ z
  · rw [ite_eq_left h1] at hcap; omega
  rw [ite_eq_right h1] at hcap
  by_cases h2 : z = 11
  · rw [ite_eq_left h2] at hcap; omega
  rw [ite_eq_right h2] at hcap
  by_cases h3 : z = 10
  · rw [ite_eq_left h3] at hcap; omega
  rw [ite_eq_right h3] at hcap
  by_cases h4 : z = 9
  · rw [ite_eq_left h4] at hcap; omega
  rw [ite_eq_right h4] at hcap
  by_cases h5 : z = 8 ∧ s = 1 ∧ K = 9
  · rw [ite_eq_left h5] at hcap
    obtain ⟨rfl, rfl, rfl⟩ := h5
    have hn_le : n ≤ 9 := by
      have hV1n : V1 = n ^ 7 := by simpa using hr.hV1_eq
      have : n ^ 7 < 7500000 := by rw [← hV1n]; exact hV1_lt_c.trans_le hcap
      by_contra hgt; push Not at hgt
      have : 10 ^ 7 ≤ n ^ 7 := Nat.pow_le_pow_left hgt 7; omega
    have hpow_lt : n ^ 7 < 2 ^ 260 := by
      calc n ^ 7 ≤ 9 ^ 7 := Nat.pow_le_pow_left hn_le 7
        _ < 2 ^ 260 := by norm_num
    exact checkNS0Exact_sound hprimUV le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hn hn_le hcap rfl (by have := hr.hV1_gt; omega) hr.hV2_pos hr.hV1_eq hr.heq
      ⟨by norm_num, by norm_num, by norm_num, hpow_lt, sqrt_lt64 (by norm_num)⟩ scaled_981_valid
  rw [ite_eq_right h5] at hcap
  by_cases h6 : z = 8 ∧ s = 1 ∧ 10 ≤ K
  · rw [ite_eq_left h6] at hcap
    obtain ⟨rfl, rfl, hK10⟩ := h6
    have hK_le := hr.hK_le
    have hn_le : n ≤ 6 := by
      have hV1n : V1 = n ^ 7 := by simpa using hr.hV1_eq
      have : n ^ 7 < 640000 := by rw [← hV1n]; exact hV1_lt_c.trans_le hcap
      by_contra hgt; push Not at hgt
      have : 7 ^ 7 ≤ n ^ 7 := Nat.pow_le_pow_left hgt 7; omega
    have hpow_lt : n ^ 7 < 2 ^ 260 := by
      calc n ^ 7 ≤ 6 ^ 7 := Nat.pow_le_pow_left hn_le 7
        _ < 2 ^ 260 := by norm_num
    have hK_cases : K = 10 ∨ K = 11 ∨ K = 12 ∨ K = 13 ∨ K = 14 ∨ K = 15 := by omega
    rcases hK_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkNS0Exact_sound hprimUV le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hn_le hcap rfl (by have := hr.hV1_gt; omega) hr.hV2_pos hr.hV1_eq hr.heq ⟨by norm_num, by norm_num, by norm_num, hpow_lt, sqrt_lt64 (by norm_num)⟩ scaled_81_10_valid
    · exact checkNS0Exact_sound hprimUV le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hn_le hcap rfl (by have := hr.hV1_gt; omega) hr.hV2_pos hr.hV1_eq hr.heq ⟨by norm_num, by norm_num, by norm_num, hpow_lt, sqrt_lt64 (by norm_num)⟩ scaled_81_11_valid
    · exact checkNS0Exact_sound hprimUV le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hn_le hcap rfl (by have := hr.hV1_gt; omega) hr.hV2_pos hr.hV1_eq hr.heq ⟨by norm_num, by norm_num, by norm_num, hpow_lt, sqrt_lt64 (by norm_num)⟩ scaled_81_12_valid
    · exact checkNS0Exact_sound hprimUV le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hn_le hcap rfl (by have := hr.hV1_gt; omega) hr.hV2_pos hr.hV1_eq hr.heq ⟨by norm_num, by norm_num, by norm_num, hpow_lt, sqrt_lt64 (by norm_num)⟩ scaled_81_13_valid
    · exact checkNS0Exact_sound hprimUV le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hn_le hcap rfl (by have := hr.hV1_gt; omega) hr.hV2_pos hr.hV1_eq hr.heq ⟨by norm_num, by norm_num, by norm_num, hpow_lt, sqrt_lt64 (by norm_num)⟩ scaled_81_14_valid
    · exact checkNS0Exact_sound hprimUV le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hn_le hcap rfl (by have := hr.hV1_gt; omega) hr.hV2_pos hr.hV1_eq hr.heq ⟨by norm_num, by norm_num, by norm_num, hpow_lt, sqrt_lt64 (by norm_num)⟩ scaled_81_15_valid
  rw [ite_eq_right h6] at hcap
  by_cases h7 : z = 8 ∧ s = 4 ∧ K = 9
  · rw [ite_eq_left h7] at hcap
    exact scaled_floor_elim hp hn hr (Or.inl ⟨h7.2.2, h7.1, h7.2.1, hcap⟩)
  rw [ite_eq_right h7] at hcap
  by_cases h8 : z = 8 ∧ s = 4 ∧ 10 ≤ K
  · rw [ite_eq_left h8] at hcap; omega
  rw [ite_eq_right h8] at hcap
  by_cases h9 : z = 8
  · rw [ite_eq_left h9] at hcap; omega
  rw [ite_eq_right h9] at hcap
  by_cases h10 : z = 7 ∧ s = 2
  · rw [ite_eq_left h10] at hcap; omega
  rw [ite_eq_right h10] at hcap
  by_cases h11 : z = 7
  · rw [ite_eq_left h11] at hcap; omega
  rw [ite_eq_right h11] at hcap
  by_cases h12 : (K, z, s) = (6, 5, 4)
  · rw [ite_eq_left h12] at hcap; omega
  rw [ite_eq_right h12] at hcap
  by_cases h13 : (K, z, s) = (7, 5, 3)
  · rw [ite_eq_left h13] at hcap; omega
  rw [ite_eq_right h13] at hcap
  by_cases h14 : (K, z, s) = (7, 5, 4)
  · rw [ite_eq_left h14] at hcap; omega
  rw [ite_eq_right h14] at hcap
  by_cases h15 : (K, z, s) = (7, 6, 2)
  · rw [ite_eq_left h15] at hcap
    have hn_le := hn762 h15
    simp only [Prod.mk.injEq] at h15
    obtain ⟨rfl, rfl, rfl⟩ := h15
    have hpow_lt : n ^ 4 < 2 ^ 260 := by
      calc n ^ 4 ≤ 161 ^ 4 := Nat.pow_le_pow_left hn_le 4
        _ < 2 ^ 260 := by norm_num
    exact checkNS0Exact_sound hprimUV (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hn hn_le hcap rfl (by have := hr.hV1_gt; omega) hr.hV2_pos hr.hV1_eq hr.heq
      ⟨by norm_num, by norm_num, by norm_num, hpow_lt, sqrt_lt64 (by norm_num)⟩ scaled_762_valid
  rw [ite_eq_right h15] at hcap
  by_cases h16 : (K, z, s) = (7, 6, 4)
  · rw [ite_eq_left h16] at hcap
    simp only [Prod.mk.injEq] at h16
    exact scaled_floor_elim hp hn hr (Or.inr ⟨h16.1, h16.2.1, h16.2.2, hcap⟩)
  rw [ite_eq_right h16] at hcap
  by_cases h17 : (K, z, s) = (7, 6, 5)
  · rw [ite_eq_left h17] at hcap; omega
  rw [ite_eq_right h17] at hcap
  by_cases h18 : (K, z, s) = (8, 6, 5)
  · rw [ite_eq_left h18] at hcap; omega
  rw [ite_eq_right h18] at hcap
  by_cases h19 : (K, z, s) = (10, 6, 4)
  · rw [ite_eq_left h19] at hcap; omega
  rw [ite_eq_right h19] at hcap
  omega

/-- **Certificate 4**: eliminates all 11 Runge signatures unconditionally. -/
theorem scaled_runge_11_elim {a b c n K z s U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n) (hr : ScaledReduced a b c n K z s U V1 V2)
    (hmem : (K, z, s) ∈ Reduction.runge11) : False := by
  have ⟨hX3, hYpos, hWpos, hpyth, heq⟩ :
      3 ≤ U * n ∧ 0 < V1 * V2 * n ∧ 0 < c * n ∧
      (U * n) ^ 2 + (V1 * V2 * n) ^ 2 = (c * n) ^ 2 ∧
      (U * n) ^ K + (V1 * V2 * n) ^ s = (c * n) ^ z := by
    have ⟨ha3, hb3, _, _, _, _⟩ := pyth_bounds hp
    have hU3 : 3 ≤ U := by rcases hr.uv_perm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hVp : 0 < V1 * V2 := mul_pos (by have := hr.hV1_gt; omega) hr.hV2_pos
    have hpyth_uv : U ^ 2 + (V1 * V2) ^ 2 = c ^ 2 := by
      rcases hr.uv_perm with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> (rw [h]; linarith [hp.2.2.2.2])
    refine ⟨by nlinarith only [hU3, hn], mul_pos hVp (by omega), mul_pos hp.2.2.1 (by omega), ?_, ?_⟩
    · calc (U * n) ^ 2 + (V1 * V2 * n) ^ 2
          = (U ^ 2 + (V1 * V2) ^ 2) * n ^ 2 := by ring
        _ = c ^ 2 * n ^ 2 := by rw [hpyth_uv]
        _ = (c * n) ^ 2 := by ring
    · have e1 : (U * n) ^ K = n ^ z * (U ^ K * n ^ (K - z)) := by
        calc (U * n) ^ K = U ^ K * n ^ K := mul_pow U n K
          _ = U ^ K * (n ^ z * n ^ (K - z)) := by rw [← pow_add, Nat.add_sub_of_le hr.hz_lt_K.le]
          _ = n ^ z * (U ^ K * n ^ (K - z)) := by ring
      have e2 : (V1 * V2 * n) ^ s = n ^ z * V2 ^ s := by
        calc (V1 * V2 * n) ^ s = V1 ^ s * V2 ^ s * n ^ s := by rw [mul_pow, mul_pow]
          _ = n ^ (z - s) * V2 ^ s * n ^ s := by rw [hr.hV1_eq]
          _ = (n ^ (z - s) * n ^ s) * V2 ^ s := by ring
          _ = n ^ z * V2 ^ s := by rw [← pow_add, Nat.sub_add_cancel hr.hs_lt_z.le]
      have e3 : (c * n) ^ z = n ^ z * c ^ z := by rw [mul_pow, mul_comm]
      rw [e1, e2, e3, ← mul_add, hr.heq]
  have hprimUV : PythPrim U (V1 * V2) c := by
    rcases hr.uv_perm with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [h]; exact hp
    · rw [h]; exact ⟨hp.2.1, hp.1, hp.2.2.1, hp.2.2.2.1.symm, by linarith [hp.2.2.2.2]⟩
  rcases RungeCerts.scaled_runge11_X_bound hp hn hr hmem with
    ⟨rfl, rfl, rfl, hlt⟩ | ⟨rfl, rfl, rfl, hlt⟩ | ⟨rfl, rfl, rfl, hlt⟩ |
    ⟨rfl, rfl, rfl, hlt⟩ | ⟨rfl, rfl, rfl, hlt⟩ | ⟨rfl, rfl, rfl, hlt⟩ |
    ⟨rfl, rfl, rfl, hlt⟩ | ⟨rfl, rfl, rfl, hlt⟩ | ⟨rfl, rfl, rfl, hlt⟩ |
    ⟨rfl, rfl, rfl, hlt⟩ | ⟨rfl, rfl, rfl, hlt⟩
  · exact checkXRange_sound le_rfl (by norm_num) hX3 (by omega) (by omega) hYpos hWpos hpyth heq xRange_431_valid
  · exact checkXRange_sound (by norm_num) (by norm_num) hX3 (by omega) (by omega) hYpos hWpos hpyth heq xRange_432_valid
  · exact checkXRange_sound le_rfl (by norm_num) hX3 (by omega) (by omega) hYpos hWpos hpyth heq xRange_541_valid
  · exact checkXRange_sound (by norm_num) (by norm_num) hX3 (by omega) (by omega) hYpos hWpos hpyth heq xRange_542_valid
  · exact checkXRange_sound (by norm_num) (by norm_num) hX3 (by omega) (by omega) hYpos hWpos hpyth heq xRange_543_valid
  · exact checkXRange_sound le_rfl (by norm_num) hX3 (by omega) (by omega) hYpos hWpos hpyth heq xRange_651_valid
  · exact checkXRange_sound (by norm_num) (by norm_num) hX3 (by omega) (by omega) hYpos hWpos hpyth heq xRange_652_valid
  · exact checkXRange_sound le_rfl (by norm_num) hX3 (by omega) (by omega) hYpos hWpos hpyth heq xRange_751_valid
  · exact checkXRange_sound (by norm_num) (by norm_num) hX3 (by omega) (by omega) hYpos hWpos hpyth heq xRange_752_valid
  · -- (7, 6, 1): Fiber.six clamp -> n ≤ 7, log c ≤ 31.43 -> c ≤ 45e12
    have hlogX : Real.log ((U * n : ℕ) : ℝ) ≤ 269 / 10 := by
      have hUn_le : ((U * n : ℕ) : ℝ) ≤ (48 : ℝ) * (10 : ℝ) ^ (10 : ℕ) := by
        have hN : U * n ≤ 48 * 10 ^ 10 := by
          calc U * n ≤ 480000000000 := by omega
            _ = 48 * 10 ^ 10 := by norm_num
        calc ((U * n : ℕ) : ℝ) ≤ ((48 * 10 ^ 10 : ℕ) : ℝ) := by exact_mod_cast hN
          _ = (48 : ℝ) * (10 : ℝ) ^ (10 : ℕ) := by norm_num
      have h1 : Real.log ((U * n : ℕ) : ℝ) ≤ Real.log ((48 : ℝ) * (10 : ℝ) ^ (10 : ℕ)) :=
        Real.log_le_log (by exact_mod_cast (show 0 < U * n by omega)) hUn_le
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
      have h48 : Real.log (48 : ℝ) + ((10 : ℕ) : ℝ) * Real.log (10 : ℝ) ≤ 269 / 10 := by
        push_cast; beal_num
      exact h1.trans h48
    have ⟨hn7, hlogc⟩ := HexFiberAnalytic.scaled_761_fiber_clamp hp hn hr hlogX
    have hc_le : c ≤ 45000000000000 := by
      have h45 : (3143 : ℝ) / 100 < Real.log (45 : ℝ) + ((12 : ℕ) : ℝ) * Real.log (10 : ℝ) := by
        push_cast; beal_num
      have h45_eq : Real.log (45 : ℝ) + ((12 : ℕ) : ℝ) * Real.log (10 : ℝ) =
          Real.log ((45 : ℝ) * (10 : ℝ) ^ (12 : ℕ)) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have hlt_log : Real.log (c : ℝ) < Real.log ((45 : ℝ) * (10 : ℝ) ^ (12 : ℕ)) :=
        lt_of_le_of_lt hlogc (h45_eq ▸ h45)
      have hc_lt : (c : ℝ) < (45 : ℝ) * (10 : ℝ) ^ (12 : ℕ) :=
        (Real.log_lt_log_iff (by exact_mod_cast hp.2.2.1) (by positivity)).mp hlt_log
      have hc_lt' : (c : ℝ) < ((45000000000000 : ℕ) : ℝ) := by
        calc (c : ℝ) < (45 : ℝ) * (10 : ℝ) ^ (12 : ℕ) := hc_lt
          _ = ((45000000000000 : ℕ) : ℝ) := by norm_num
      have hc_ltN : c < 45000000000000 := by exact_mod_cast hc_lt'
      omega
    have hpow_lt : n ^ 5 < 2 ^ 260 := by
      calc n ^ 5 ≤ 7 ^ 5 := Nat.pow_le_pow_left hn7 5
        _ < 2 ^ 260 := by norm_num
    exact checkNS0Exact_sound hprimUV le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hn hn7 hc_le rfl (by have := hr.hV1_gt; omega) hr.hV2_pos hr.hV1_eq hr.heq
      ⟨by norm_num, by norm_num, by norm_num, hpow_lt, sqrt_lt64 (by norm_num)⟩ scaled_761_valid
  · -- (7, 6, 3): low-λ (V1^2 ≤ c) vs high-λ (c < V1^2)
    by_cases hlam : V1 ^ 2 ≤ c
    · have hc_le := HexFiberAnalytic.scaled_763_low_lam_bound hp hn hr hlam
      have hn_eq : n = V1 := (Nat.pow_left_inj (by norm_num : 3 ≠ 0)).mp (by simpa using hr.hV1_eq.symm)
      have hn_le : n ≤ 6855 := by
        rw [hn_eq]; by_contra hgt; push Not at hgt
        have h6856 : 6856 ^ 2 ≤ V1 ^ 2 := Nat.pow_le_pow_left hgt 2
        norm_num at h6856; omega
      have hpow_lt : n ^ 3 < 2 ^ 260 := by
        calc n ^ 3 ≤ 6855 ^ 3 := Nat.pow_le_pow_left hn_le 3
          _ < 2 ^ 260 := by norm_num
      exact checkNS0Exact_sound hprimUV (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hn hn_le hc_le rfl (by have := hr.hV1_gt; omega) hr.hV2_pos hr.hV1_eq hr.heq
        ⟨by norm_num, by norm_num, by norm_num, hpow_lt, sqrt_lt64 (by norm_num)⟩ scaled_763_lo_valid
    · push Not at hlam
      exact scaled_763_high_elim hp hn hr hlt hlam

end Jesmanowicz.FiniteScan
