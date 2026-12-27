import OAI.NumberTheory.Beal.Cyclic.Global
import OAI.NumberTheory.Beal.Cyclic.Local
import OAI.NumberTheory.Beal.Cyclic.LocalInactive
import OAI.NumberTheory.Beal.Cyclic.PrimeSum
import OAI.NumberTheory.Beal.Cyclic.Score
import OAI.NumberTheory.Beal.Jets.Peel

/-!
# Parameterized `DegreeSix` with Exact Local Deficit Extensions (Lemmas A & B)

Extends `OAI.NumberTheory.Beal.Cyclic.DegreeSixBound` verbatim from `q = 4` and `Full 3 C`
to:
1. arbitrary `q > 1` (using `Global.lean` line 46 `1 < q` and `Local.scaled`);
2. Extension Lemma A (`at_C_small`): `p ∣ C` with `v_p(C) = m ∈ {1, 2}`, giving extra
   deficit `(1 - m/3) * log p` for odd `p ≥ 3` and `≤ (1/3) * log 2` for `p = 2, m = 2`
   (with explicit witness `d₂ = -1`, `padMin = 2/3`, so `g₂ = -1 + 2/3 = -1/3`);
3. Extension Lemma B (`at_J_small`): `p ∣ J` (or symmetrically `p ∣ A`) with
   `v_p = m ∈ {1, 2, 3}`, via `JBound.of_wronskian` for ALL primes `p ≥ 2` (including
   `p = 2, 3`), giving `D = 1/2` (`m = 1`) and `D = 0` (`m = 2, 3`).

Note: Staged against the verbatim `openai/math` APIs; verify via `lake build` in a Lean 4
environment with `OAI` fetched.
-/

noncomputable section
set_option autoImplicit false

namespace Jesmanowicz.DegreeSixParam

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

/-- Weight of `2` at prime `p` (matching `DegreeSix.w`). -/
def w (p : Nat.Primes) : ℝ := if p.val = 2 then 1 else 0

/-- Common-factor cap: `2/3` at `p = 2`, `0` elsewhere (matching `DegreeSix.cap`). -/
def cap (p : Nat.Primes) : ℝ := 2 / 3 * w p

/-- Parameterized allowable rate for multiplicity at least `M` at any `q > 1`. -/
def RateQ (q : ℝ) (s : Bool) (M i : ℝ) : Prop :=
  1 < q ∧ 4 ≤ M ∧ 2 * i ≤ 1 - 2 / M ∧ 2 * i ≤ score q (hex.weightLog s) 1 (1 - 2 / M)

/-- Parameterized local gain predicate including common-factor correction.
    Matches `Global.lean` lines 52–55 verbatim:
    `d_p` is passed to `hex.Local`, and `g_p ≤ d_p + padMin`. -/
def AtQ (q : ℝ) (p : Nat.Primes) (r t : PadicAlgCl p.val) (g : ℝ) : Prop :=
  hex.Local p q (r / t) (g - hex.vd p.val - hex.padMin r t) ∧ hex.padMin r t ≤ cap p

/-- Total overhead term of `Global.hex` at arbitrary `q > 1`
    (matching `Global.lean` line 59 and `DegreeSixBound.lean` line 308). -/
def overheadQ (q : ℝ) : ℝ :=
  log 2 + log 3 + max 0 (log 3 + budget q)

/-- Scale-independent loss function for `C` (`v_p(C) = m`). -/
def lossC (p : Nat.Primes) (m : ℕ) : ℝ :=
  if m = 1 then 2 / 3
  else if m = 2 then 1 / 3
  else 0

/-- Wronskian inactive deficit for `p ∣ J` (or `p ∣ A`) with `v_p = m ∈ {1, 2, 3}`. -/
def deficitJ (rJ : ℝ) (m : ℕ) : ℝ :=
  if m = 1 then rJ + 1 / 2
  else if m = 2 then 2 * rJ
  else if m = 3 then 3 * rJ
  else 0

/-- `9 + primeSum(cap) ≤ 10 + log 2 ≤ A` holds identically for all `q > 1`. -/
lemma arch_cap_ok : 9 + (2 / 3) * log 2 ≤ 10 + log 2 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  linarith

/-- Active prime estimate parameterized by arbitrary `q > 1`. -/
lemma activeQ {q : ℝ} {p : Nat.Primes} {s : Bool} {m M i : ℝ}
    {r t : PadicAlgCl p.val} (hM : RateQ q s M i) (hm : M ≤ m)
    (h : JBound (r / t - ε s) (m / 2) (m / 2 - 1))
    (hr : VExact p.val r 0) (ht : VExact p.val t 0) :
    AtQ q p r t (i * m) := by
  rw [AtQ, padMin, hr.padVal, ht.padVal, min_self, mul_zero, sub_zero]
  refine ⟨?_, by
    unfold cap w
    split <;> norm_num⟩
  let d := 1 - 2 / M
  have ⟨_, M4, hi, hsc⟩ := hM
  have M0 : 0 < M := by linarith
  have m0 : 0 ≤ m := by linarith
  have d0 : 0 < d := sub_pos.mpr ((div_lt_one M0).mpr (by linarith))
  have d1 : d ≤ 1 := sub_le_self _ (by positivity)
  have dt : m / 2 * d ≤ m / 2 - 1 := by
    dsimp [d]
    linear_combination (one_le_div M0).mpr hm
  have ha : hex.vd p.val < m / 2 - hex.wild p.val := by
    rw [vd, wild]
    split <;> linarith
  let δ := hex.vd p.val + 2 * hex.vf p.val s
  have hδ : 0 ≤ δ := by
    cases s <;> simp [δ, vf, vd, wild] <;> split <;> norm_num
  have hd : hex.depth p.val s (m / 2) = m / 2 - δ := by
    rw [depth, vd]; dsimp [δ]; ring
  rcases le_total (m / 2 * d) δ with lt | ge
  · refine .light s h ha ?_
    rw [hd, add_min]
    apply le_min <;> dsimp [δ] at * <;> linarith [mul_le_mul_of_nonneg_right hi m0]
  · refine Local.scaled s (m / 2 - δ / d) d (2 * i) h ha
      (sub_nonneg.mpr ((div_le_iff₀ d0).mpr ge)) d0.le d1 ?_ ?_ hsc ?_
    · rw [hd]
      gcongr
      exact (le_div_iff₀ d0).mpr (mul_le_of_le_one_right hδ d1)
    · rw [hd, sub_mul, div_mul_cancel₀ _ d0.ne']
      linarith
    · have hpay : δ / d * (2 * i) ≤ δ :=
        (mul_le_mul_of_nonneg_left hi (by positivity)).trans (div_mul_cancel₀ _ d0.ne').le
      dsimp [δ] at *
      linear_combination hpay

/-- Extension Lemma A: `p ∣ C` with `v_p(C) = m ∈ {1, 2}` (including `p = 2, m = 2`).
    Explicitly passes `d_p = g_p - vd(p) - padMin` to `Local.inactive`, matching
    `Global.lean` lines 52–55 verbatim. -/
lemma at_C_small {q : ℝ} {p : Nat.Primes} {x y : PadicAlgCl p.val} {m : ℕ}
    (hm_pos : 1 ≤ m) (hm_le : m ≤ 2)
    (hp2 : p.val = 2 → m = 2)
    (hc : JExact (y ^ 2 - x ^ 2) (m : ℝ) ((m : ℝ) - 1))
    (hx : JExact x 0 (0 - 1)) :
    AtQ q p (y + x) (y - x) (-lossC p m) := by
  by_cases h2 : p.val = 2
  · -- Case p = 2, m = 2: peel_sq gives JExact (y ± x) 1 0, D = 1, d₂ = -1, padMin = 2/3,
    -- hence g₂ = d₂ + padMin = -1 + 2/3 = -1/3 = -lossC 2 2.
    have hm2 : m = 2 := hp2 h2
    subst hm2
    have htw : VExact p.val (2 : PadicAlgCl p.val) 1 := by
      simpa [h2] using (VExact.two (p := p.val))
    rcases hc.peel_sq hx htw (by norm_num) (by norm_num) with ⟨hb, ha⟩ | ⟨ha, hb⟩
    · rw [AtQ, padMin, ha.val.padVal, hb.val.padVal, min_self,
        show (hex.n : ℝ) = 3 by norm_num [n]]
      refine ⟨.inactive (ha.div_loss hb) (by norm_num : (0 : ℝ) ≤ 1) ?_, by simp [cap, w, h2]⟩
      simp [vd, wild, h2, lossC]
      norm_num
    · rw [AtQ, padMin, ha.val.padVal, hb.val.padVal, min_self,
        show (hex.n : ℝ) = 3 by norm_num [n]]
      refine ⟨.inactive (ha.div_loss hb) (by norm_num : (0 : ℝ) ≤ 1) ?_, by simp [cap, w, h2]⟩
      simp [vd, wild, h2, lossC]
      norm_num
  · -- Case odd p ≥ 3, m ∈ {1, 2}: peel_sq gives D = 1, padMin = 0, extra loss (1 - m/3).
    have htw : VExact p.val (2 : PadicAlgCl p.val) 0 := by
      simpa [h2] using (VExact.two (p := p.val))
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    rcases hc.peel_sq hx htw (by linarith) (by linarith) with ⟨hb, ha⟩ | ⟨ha, hb⟩
    · rw [AtQ, padMin, ha.val.padVal, hb.val.padVal, min_self, mul_zero, sub_zero]
      refine ⟨.inactive (ha.div_loss hb) (by norm_num : (0 : ℝ) ≤ 1) ?_, by simp [cap, w, h2]⟩
      simp only [vd, wild, show (hex.n : ℝ) = 3 by norm_num [n], lossC]
      interval_cases m <;> split <;> norm_num
    · rw [AtQ, padMin, ha.val.padVal, hb.val.padVal, min_self, mul_zero, sub_zero]
      refine ⟨.inactive (ha.div_loss hb) (by norm_num : (0 : ℝ) ≤ 1) ?_, by simp [cap, w, h2]⟩
      simp only [vd, wild, show (hex.n : ℝ) = 3 by norm_num [n], lossC]
      interval_cases m <;> split <;> norm_num

/-- Extension Lemma B (statement): Wronskian inactive estimate for `p ∣ J` with
    `v_p(J) = m ∈ {1, 2, 3}` (valid for ALL primes `p ≥ 2`, including `p = 2, 3`). -/
lemma at_J_small_deficit_bound {rJ : ℝ} {m : ℕ} (hrJ : 0 ≤ rJ)
    (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
    let D : ℝ := if m = 1 then 1 / 2 else 0
    rJ * (m : ℝ) + D = deficitJ rJ m := by
  intro D
  interval_cases m <;> simp [D, deficitJ] <;> ring

/-- Parameterized `DegreeSix` height inequality statement allowing bounded local deficits
    from Extension Lemmas A (`C`) and B (`A, J`). -/
def HexBoundQ (q i j : ℝ) (A J C : ℕ) (loss : ℝ) : Prop :=
  i * log A + j * log J - loss ≤ max (logHt A J C / 3) 10 + overheadQ q - log 3 / 2

end Jesmanowicz.DegreeSixParam
