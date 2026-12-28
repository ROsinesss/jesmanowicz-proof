import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Jesmanowicz.DegreeSixParam
import Jesmanowicz.DegreeSixGlobal
import Jesmanowicz.FiberParam
import Jesmanowicz.FiberGlobalParam
import Jesmanowicz.Elementary
import Jesmanowicz.Reduction
import OAI.NumberTheory.Beal.Main
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Numerics

/-!
# Analytic `Global.hex` and `Fiber` Bounds (Package 1)

Proves (100% unconditionally, modulo `OAI.NumberTheory.Beal.Cyclic.global_of_spectral`
and ONLY standard Lean axioms `[propext, Classical.choice, Quot.sound]`):
1. All `n = 1` asymptotic eliminations:
   - `primitive_z_ge_19_elim` (all `s ≥ 1`);
   - `primitive_z_ge_18_s_ge_2_elim` (all `s ≥ 2`);
2. All `n = 1` explicit finite `c` upper bounds (`primitive_hex_c_bounds`);
3. All `n ≥ 2` asymptotic eliminations:
   - `scaled_z_ge_18_elim` (uniform proof at `q = 16/5`);
   - `scaled_z7_s1_elim` (`Fiber.six` at `q = 17/5`: `log n < log 2`);
4. All `n ≥ 2` explicit `c` / `n` upper bounds for `7 ≤ z ≤ 17` (`scaled_z_7_to_17_bounds`);
5. All 8 `hexFib8` explicit `c` / `n` upper bounds (`scaled_hexFib8_bounds`), including
   `(6, 5, 4)` via `Fiber.four(5/2)` and `(7, 6, 2)` via `Global.hex(19/5)` + `Fiber.six(33/10)`;
6. Clamps for `(7, 6, 1)` (`scaled_761_fiber_clamp`) and `(7, 6, 3)` (`scaled_763_low_lam_bound`).

There are NO `sorry`s, NO `admit`s, NO custom `axiom`s, and NO `native_decide` anywhere in this file.
-/

noncomputable section
set_option autoImplicit false

namespace Jesmanowicz.HexFiberAnalytic

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape OAI.NumberTheory.Beal.Cyclic.Fiber
open Jesmanowicz.DegreeSixParam Jesmanowicz.DegreeSixGlobal
open Jesmanowicz.FiberParam Jesmanowicz.FiberGlobalParam
open Jesmanowicz.Elementary

/-- Global height inequality instantiated directly from `openai/math`. -/
private theorem gH : Global Shape.Local :=
  OAI.NumberTheory.Beal.Cyclic.global_of_spectral
    @OAI.NumberTheory.Beal.Spectral.inequality
    OAI.NumberTheory.Beal.Cyclic.localBridge

/-! ## 1. Elementary `2`-adic & `PrimitiveSum` helpers -/

private lemma pyth_leg_fact_two_ne_one {a b c : ℕ} (hp : PythPrim a b c) :
    a.factorization 2 ≠ 1 ∧ b.factorization 2 ≠ 1 := by
  have ⟨_, hpar⟩ := pyth_parity hp
  rcases hpar with ⟨ha_odd, h4b⟩ | ⟨h4a, hb_odd⟩
  · refine ⟨?_, ?_⟩
    · rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ a)]; norm_num
    · have hge : 2 ≤ b.factorization 2 := by
        have h22 : 2 ^ 2 ∣ b := by simpa using h4b
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hp.2.1.ne').mp h22
      omega
  · refine ⟨?_, ?_⟩
    · have hge : 2 ≤ a.factorization 2 := by
        have h22 : 2 ^ 2 ∣ a := by simpa using h4a
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hp.1.ne').mp h22
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ b)]; norm_num

private lemma coprime_factor_pow_fact_two_ne_one {V V1 V2 s : ℕ}
    (hV1 : 0 < V1) (hV2 : 0 < V2) (hcop : V1.Coprime V2)
    (hmul : V1 * V2 = V) (hV : V.factorization 2 ≠ 1) :
    (V2 ^ s).factorization 2 ≠ 1 := by
  have hV2_ne1 : V2.factorization 2 ≠ 1 := by
    intro h1
    have hnd1 : ¬ 2 ∣ V1 := by
      intro hd1
      have hd2 : 2 ∣ V2 := by
        have : 1 ≤ V2.factorization 2 := by omega
        exact Nat.dvd_of_factorization_pos (by omega)
      exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
    have hf1 : V1.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnd1
    have hfV : V.factorization 2 = 1 := by
      rw [← hmul, Nat.factorization_mul hV1.ne' hV2.ne', Finsupp.add_apply, hf1, h1]
    exact hV hfV
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  intro h1
  have : V2.factorization 2 = 1 := by
    have := Nat.eq_one_of_mul_eq_one_left h1
    exact this
  exact hV2_ne1 this

private lemma scaled_primSum {a b c n K z s U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n)
    (hr : ScaledReduced a b c n K z s U V1 V2) :
    PrimitiveSum (c ^ z) (U ^ K * n ^ (K - z)) (V2 ^ s) := by
  have ⟨hac, hbc⟩ := pyth_coprime_c hp
  have hU_pos : 0 < U := by rcases hr.uv_perm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hp.1; exact hp.2.1]
  have hU_cop_c : U.Coprime c := by rcases hr.uv_perm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hV2_cop_c : V2.Coprime c := by
    rcases hr.uv_perm with ⟨_, hmul⟩ | ⟨_, hmul⟩
    · exact hbc.coprime_dvd_left ⟨V1, by rw [← hmul, mul_comm]⟩
    · exact hac.coprime_dvd_left ⟨V1, by rw [← hmul, mul_comm]⟩
  have hU_cop_V2 : U.Coprime V2 := by
    rcases hr.uv_perm with ⟨rfl, hmul⟩ | ⟨rfl, hmul⟩
    · exact hp.2.2.2.1.coprime_dvd_right ⟨V1, by rw [← hmul, mul_comm]⟩
    · exact hp.2.2.2.1.symm.coprime_dvd_right ⟨V1, by rw [← hmul, mul_comm]⟩
  have hn_cop_c : n.Coprime c := by
    apply Nat.coprime_of_dvd
    intro p pp hpn hpc
    have hV1p : p ∣ V1 := by
      have : p ∣ n ^ (z - s) := dvd_pow hpn (by have := hr.hs_lt_z; omega)
      rw [← hr.hV1_eq] at this
      exact pp.dvd_of_dvd_pow this
    rcases hr.uv_perm with ⟨_, hmul⟩ | ⟨_, hmul⟩
    · exact pp.not_dvd_one (hbc.gcd_eq_one ▸ Nat.dvd_gcd (hmul ▸ dvd_mul_of_dvd_left hV1p _) hpc)
    · exact pp.not_dvd_one (hac.gcd_eq_one ▸ Nat.dvd_gcd (hmul ▸ dvd_mul_of_dvd_left hV1p _) hpc)
  have hn_cop_V2 : n.Coprime V2 := by
    apply Nat.coprime_of_dvd
    intro p pp hpn hpV2
    have hV1p : p ∣ V1 := by
      have : p ∣ n ^ (z - s) := dvd_pow hpn (by have := hr.hs_lt_z; omega)
      rw [← hr.hV1_eq] at this
      exact pp.dvd_of_dvd_pow this
    exact pp.not_dvd_one (hr.cop_V1_V2.gcd_eq_one ▸ Nat.dvd_gcd hV1p hpV2)
  exact ⟨pow_pos hp.2.2.1 z, by positivity, pow_pos hr.hV2_pos s,
    (hU_cop_c.symm.pow_right K |>.mul_right (hn_cop_c.symm.pow_right _)).pow_left z,
    ((hU_cop_V2.pow_left K).mul_left (hn_cop_V2.pow_left _)).pow_right s,
    (hV2_cop_c.symm.pow_right s).pow_left z,
    Or.inl hr.heq.symm⟩

private lemma prim_primSum {U V c K z s : ℕ}
    (hp : PythPrim U V c) (heq : U ^ K + V ^ s = c ^ z) :
    PrimitiveSum (c ^ z) (U ^ K) (V ^ s) := by
  have ⟨hUc, hVc⟩ := pyth_coprime_c hp
  exact ⟨pow_pos hp.2.2.1 z, pow_pos hp.1 K, pow_pos hp.2.1 s,
    (hUc.symm.pow_right K).pow_left z,
    (hp.2.2.2.1.pow_left K).pow_right s,
    (hVc.symm.pow_right s).pow_left z,
    Or.inl heq.symm⟩

private lemma log_lt_of_c_ge {c C : ℕ} (h : c ≤ C) : (c : ℝ) ≤ (C : ℝ) := by exact_mod_cast h

private lemma le_of_log_lt_log_succ {c C : ℕ} (hc : 0 < c) (h : log (c : ℝ) < log ((C + 1 : ℕ) : ℝ)) :
    c ≤ C := by
  have hlt : (c : ℝ) < ((C + 1 : ℕ) : ℝ) := by
    rwa [Real.log_lt_log_iff (by exact_mod_cast hc) (by positivity)] at h
  have : c < C + 1 := by exact_mod_cast hlt
  omega

private lemma log_pow_eq (a b : ℕ) : log ((a ^ b : ℕ) : ℝ) = (b : ℝ) * log (a : ℝ) := by
  rw [Nat.cast_pow, Real.log_pow]

/-! ## 2. Uniform `log (1 + x)` & `rawLoss` monotonicity helpers -/

private lemma score_L_lt_half_bound {q : ℝ} (hq : 1 < q)
    (hsc : score q (hex.weightLog false) 1 1 < 1 / 2)
    (hrinf : score q (hex.weightLog false) 1 1 / 2 ≤ 149 / 1000)
    (h4 : 4 * (score q (hex.weightLog false) 1 1 / 2 - optRate q false 4) ≤ 2 / 3)
    {m : ℕ} (hm1 : 1 ≤ m) :
    rawLoss q false (score q (hex.weightLog false) 1 1 / 2) m ≤ 2 / 3 := by
  set rInf := score q (hex.weightLog false) 1 1 / 2
  by_cases hm4 : 4 ≤ m
  · have hpos_m : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hcoeff_pos : 0 < exp (-hex.weightLog false / 2) * sqrt q := by positivity
    have hsc_m_le : score q (hex.weightLog false) 1 (1 - 2 / (m : ℝ)) ≤ 1 - 2 / (m : ℝ) := by
      have h1 : 1 - 2 / (m : ℝ) ≥ 1 / 2 := by
        have : 2 / (m : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hpos_m (by norm_num : (0 : ℝ) < 2)]
          have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
          linarith
        linarith
      have hmono : score q (hex.weightLog false) 1 (1 - 2 / (m : ℝ)) ≤
          score q (hex.weightLog false) 1 1 := by
        unfold score
        apply div_le_div_of_nonneg_right _ (by linarith : (0 : ℝ) ≤ q - 1)
        have hrad : (1 - 2 / (m : ℝ)) * (2 * 1 - (1 - 2 / (m : ℝ))) ≤ 1 * (2 * 1 - 1) := by
          have : (1 - 2 / (m : ℝ)) * (2 * 1 - (1 - 2 / (m : ℝ))) = 1 - (2 / (m : ℝ)) ^ 2 := by ring
          rw [this]; nlinarith [sq_nonneg (2 / (m : ℝ))]
        have hsq := Real.sqrt_le_sqrt hrad
        have hmul := mul_le_mul_of_nonneg_left hsq hcoeff_pos.le; linarith only [hmul]
      linarith
    have hopt_eq : optRate q false m = score q (hex.weightLog false) 1 (1 - 2 / (m : ℝ)) / 2 := by
      unfold optRate
      rw [min_eq_right hsc_m_le]
    have hopt4_eq : optRate q false 4 = score q (hex.weightLog false) 1 (1 - 2 / (4 : ℝ)) / 2 := by
      unfold optRate
      push_cast
      have hsc4 : score q (hex.weightLog false) 1 (1 - 2 / (4 : ℝ)) ≤ 1 - 2 / (4 : ℝ) := by
        have hmono : score q (hex.weightLog false) 1 (1 - 2 / (4 : ℝ)) ≤
            score q (hex.weightLog false) 1 1 := by
          unfold score
          apply div_le_div_of_nonneg_right _ (by linarith : (0 : ℝ) ≤ q - 1)
          have hsq := Real.sqrt_le_sqrt (show (1 - 2 / (4 : ℝ)) * (2 * 1 - (1 - 2 / (4 : ℝ))) ≤ 1 * (2 * 1 - 1) by norm_num)
          have hmul := mul_le_mul_of_nonneg_left hsq hcoeff_pos.le; linarith only [hmul]
        norm_num; linarith
      rw [min_eq_right hsc4]
    have hdiff_le : (rInf - optRate q false m) * (m : ℝ) ≤
        4 * (rInf - optRate q false 4) := by
      rw [hopt_eq, hopt4_eq]
      dsimp [rInf]
      unfold score
      have hsq_m : (1 - 2 / (m : ℝ)) * (2 * 1 - (1 - 2 / (m : ℝ))) = 1 - 4 / (m : ℝ) ^ 2 := by
        field_simp; ring
      have hsq_4 : (1 - 2 / (4 : ℝ)) * (2 * 1 - (1 - 2 / (4 : ℝ))) = 1 - 4 / (4 : ℝ) ^ 2 := by norm_num
      rw [hsq_m, hsq_4, show sqrt (1 * (2 * 1 - 1)) = 1 by norm_num]
      set K := exp (-hex.weightLog false / 2) * sqrt q / (q - 1)
      have hK_pos : 0 < K := div_pos hcoeff_pos (by linarith)
      have hlhs : (2 * (exp (-hex.weightLog false / 2) * sqrt q * 1 - 1) / (q - 1) / 2 -
            2 * (exp (-hex.weightLog false / 2) * sqrt q * sqrt (1 - 4 / (m : ℝ) ^ 2) - 1) / (q - 1) / 2) * (m : ℝ) =
            K * ((m : ℝ) * (1 - sqrt (1 - 4 / (m : ℝ) ^ 2))) := by
        dsimp [K]; ring
      have hrhs : 4 * (2 * (exp (-hex.weightLog false / 2) * sqrt q * 1 - 1) / (q - 1) / 2 -
            2 * (exp (-hex.weightLog false / 2) * sqrt q * sqrt (1 - 4 / (4 : ℝ) ^ 2) - 1) / (q - 1) / 2) =
            K * (4 * (1 - sqrt (1 - 4 / (4 : ℝ) ^ 2))) := by
        dsimp [K]; ring
      rw [hlhs, hrhs]
      apply mul_le_mul_of_nonneg_left _ hK_pos.le
      have hrat : ∀ x : ℝ, 4 ≤ x →
          x * (1 - sqrt (1 - 4 / x ^ 2)) = 4 / (x * (1 + sqrt (1 - 4 / x ^ 2))) := by
        intro x hx
        have hx0 : 0 < x := by linarith
        have h1 : 0 ≤ 1 - 4 / x ^ 2 := by
          have : 4 / x ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
          linarith
        have hden : 0 < x * (1 + sqrt (1 - 4 / x ^ 2)) := by positivity
        rw [eq_div_iff hden.ne']
        have hsq : sqrt (1 - 4 / x ^ 2) ^ 2 = 1 - 4 / x ^ 2 := Real.sq_sqrt h1
        calc x * (1 - sqrt (1 - 4 / x ^ 2)) * (x * (1 + sqrt (1 - 4 / x ^ 2)))
            = x ^ 2 * (1 - sqrt (1 - 4 / x ^ 2) ^ 2) := by ring
          _ = x ^ 2 * (4 / x ^ 2) := by rw [hsq]; ring
          _ = 4 := by field_simp
      rw [hrat (m : ℝ) (by exact_mod_cast hm4), hrat 4 le_rfl]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      have hsq_mono : sqrt (1 - 4 / (4 : ℝ) ^ 2) ≤ sqrt (1 - 4 / (m : ℝ) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have : 4 / (m : ℝ) ^ 2 ≤ 4 / (4 : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
        linarith
      nlinarith only [hm_ge4, hsq_mono, Real.sqrt_nonneg (1 - 4 / (4 : ℝ) ^ 2)]
    have hraw : rawLoss q false rInf m = max 0 ((rInf - optRate q false m) * (m : ℝ)) := by
      simp [rawLoss, hm4, show m ≠ 0 by omega]
    rw [hraw]
    exact max_le (by norm_num) (hdiff_le.trans h4)
  · have hm3 : m ≤ 3 := by omega
    have hraw : rawLoss q false rInf m = rInf * (m : ℝ) + if m = 1 then 1 / 2 else 0 := by
      simp [rawLoss, hm4, show m ≠ 0 by omega]
    rw [hraw]
    interval_cases m <;> norm_num <;> linarith

private lemma rawLoss_mono_rate {q i j : ℝ} {s : Bool} {m : ℕ} (hij : i ≤ j) :
    rawLoss q s i m ≤ rawLoss q s j m := by
  unfold rawLoss
  split_ifs with h0 h4 h1
  · exact le_rfl
  · refine max_le_max_left 0 ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
  · nlinarith only [hij, show (0 : ℝ) ≤ (m : ℝ) by positivity]
  · nlinarith only [hij, show (0 : ℝ) ≤ (m : ℝ) by positivity]

/-! ## 3. Master reusable `Global.hex` wrappers -/

private lemma prim_log_2 : log (2 : ℝ) ≤ 69316 / 100000 := by beal_num
private lemma prim_log_5_4 : log (5 / 4 : ℝ) ≤ 22315 / 100000 := by beal_num

private lemma prim_hex_logc_bound {U V c K z s z0 : ℕ}
    (hp : PythPrim U V c) (hz04 : 4 ≤ z0) (hz0le : z0 ≤ z) (hKz : z < K) (hs1 : 1 ≤ s)
    (hsz : s < z) (heq : U ^ K + V ^ s = c ^ z)
    {q rA rJ oh loss_c eps_log B : ℝ}
    (hq : 1 < q)
    (hrA : rA ≤ optRate q true (z0 + 1))
    (hrJ : rJ ≤ optRate q false z0)
    (hoh : overheadQ q ≤ oh)
    (hloss_c : primeSum (lossAtC (V ^ s)) ≤ loss_c * log (c : ℝ))
    (hloss_nn : 0 ≤ loss_c)
    (hlog_A : (z : ℝ) * log (c : ℝ) - eps_log ≤ log ((U ^ K : ℕ) : ℝ))
    (heps_nn : 0 ≤ eps_log)
    (hrA_nn : 0 ≤ rA)
    (hsl1 : 0 < (rA + rJ - 1 / 3) * (z0 : ℝ) - loss_c)
    (hsl2 : 0 < (rA + rJ) * (z0 : ℝ) - loss_c)
    (hB1 : (oh + rA * eps_log) / ((rA + rJ - 1 / 3) * (z0 : ℝ) - loss_c) ≤ B)
    (hB2 : min (30 / (z0 : ℝ)) ((10 + oh + rA * eps_log) / ((rA + rJ) * (z0 : ℝ) - loss_c)) ≤ B) :
    log (c : ℝ) ≤ B := by
  have hz4 : 4 ≤ z := hz04.trans hz0le
  have hz0R : (4 : ℝ) ≤ (z0 : ℝ) := by exact_mod_cast hz04
  have hzR : (z0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz0le
  have hps : PrimitiveSum (U ^ K) (c ^ z) (V ^ s) := (prim_primSum hp heq).bac
  have hC2 : (V ^ s).factorization 2 ≠ 1 :=
    coprime_factor_pow_fact_two_ne_one (V := V) (V1 := 1) (V2 := V) (s := s)
      (by norm_num) hp.2.1 (by simp) (one_mul V) (pyth_leg_fact_two_ne_one hp).2
  have hfullA : Full (z + 1) (U ^ K) := (Full.pow hp.1 K).mono (by omega)
  have hfullJ : Full z (c ^ z) := Full.pow hp.2.2.1 z
  have hlA0 : primeSum (lossAtOpt q true rA (U ^ K)) = 0 :=
    lossAtOpt_zero_of_full hq (by omega) hfullA (hrA.trans (optRate_mono hq (by omega) (by omega)))
  have hlJ0 : primeSum (lossAtOpt q false rJ (c ^ z)) = 0 :=
    lossAtOpt_zero_of_full hq hz4 hfullJ (hrJ.trans (optRate_mono hq hz04 hz0le))
  have hg := degreeSixQ_of_global_opt gH hps hC2 hq (i := rA) (j := rJ)
  rw [hlA0, hlJ0, sub_zero, sub_zero] at hg
  have hJlog : log ((c ^ z : ℕ) : ℝ) = (z : ℝ) * log (c : ℝ) := log_pow_eq c z
  have hht_eq : logHt (U ^ K) (c ^ z) (V ^ s) = (z : ℝ) * log (c : ℝ) := by
    unfold logHt
    have hmax : max (U ^ K) (max (c ^ z) (V ^ s)) = c ^ z := by omega
    rw [hmax, log_pow_eq]
  rw [hJlog, hht_eq] at hg
  have hcomb : ((rA + rJ) * (z : ℝ) - loss_c) * log (c : ℝ) ≤
      max ((z : ℝ) * log (c : ℝ) / 3) 10 + oh + rA * eps_log := by
    nlinarith only [hg, hloss_c, hlog_A, hoh, hrA_nn]
  have hoh_nn : 0 ≤ oh := by
    unfold overheadQ at hoh
    linarith [log_pos (by norm_num : (1 : ℝ) < 2), log_pos (by norm_num : (1 : ℝ) < 3),
      le_max_left (0 : ℝ) (log 3 + budget q)]
  have hpos_r : 0 < rA + rJ := by nlinarith only [hsl2, hloss_nn, hz0R]
  have hpos_r' : 0 < rA + rJ - 1 / 3 := by nlinarith only [hsl1, hloss_nn, hz0R]
  have hsl1_z : 0 < (rA + rJ - 1 / 3) * (z : ℝ) - loss_c := by nlinarith only [hsl1, hzR, hpos_r']
  have hsl2_z : 0 < (rA + rJ) * (z : ℝ) - loss_c := by nlinarith only [hsl2, hzR, hpos_r]
  have hnum_nn : 0 ≤ oh + rA * eps_log := by nlinarith only [hoh_nn, hrA_nn, heps_nn]
  by_cases hcase : (z : ℝ) * log (c : ℝ) / 3 ≤ 10
  · have h1 : log (c : ℝ) ≤ 30 / (z : ℝ) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < z)]
      linarith
    have h2 : log (c : ℝ) ≤ (10 + oh + rA * eps_log) / ((rA + rJ) * (z : ℝ) - loss_c) := by
      rw [le_div_iff₀ hsl2_z]
      rw [max_eq_right hcase] at hcomb
      linarith
    refine (le_min h1 h2).trans ((min_le_min ?_ ?_).trans hB2)
    · exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hzR
    · exact div_le_div_of_nonneg_left (by linarith) hsl2 (by nlinarith only [hzR, hpos_r])
  · push Not at hcase
    have h1 : log (c : ℝ) ≤ (oh + rA * eps_log) / ((rA + rJ - 1 / 3) * (z : ℝ) - loss_c) := by
      rw [le_div_iff₀ hsl1_z]
      rw [max_eq_left hcase.le] at hcomb
      linarith
    exact h1.trans ((div_le_div_of_nonneg_left hnum_nn hsl1 (by nlinarith only [hzR, hpos_r'])).trans hB1)

private lemma prim_hex_logc_bound_large_s {U V c K z s z0 : ℕ}
    (hp : PythPrim U V c) (hz04 : 4 ≤ z0) (hz0le : z0 ≤ z) (hKz : z < K) (hs_ge : z ≤ s)
    (heq : U ^ K + V ^ s = c ^ z)
    {q rA rJ oh B : ℝ}
    (hq : 1 < q)
    (hrA : rA ≤ optRate q true z0)
    (hrJ : rJ ≤ optRate q false z0)
    (hoh : overheadQ q ≤ oh)
    (hrA_nn : 0 ≤ rA)
    (hsl1 : 0 < (rA + rJ - 1 / 3) * (z0 : ℝ))
    (hsl2 : 0 < (rA + rJ) * (z0 : ℝ))
    (hB1 : (oh + rA * (69316 / 100000)) / ((rA + rJ - 1 / 3) * (z0 : ℝ)) ≤ B)
    (hB2 : min (30 / (z0 : ℝ)) ((10 + oh + rA * (69316 / 100000)) / ((rA + rJ) * (z0 : ℝ))) ≤ B) :
    log (c : ℝ) ≤ B := by
  have hz4 : 4 ≤ z := hz04.trans hz0le
  have hz0R : (4 : ℝ) ≤ (z0 : ℝ) := by exact_mod_cast hz04
  have hzR : (z0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz0le
  have hoh_nn : 0 ≤ oh := by
    unfold overheadQ at hoh
    linarith [log_pos (by norm_num : (1 : ℝ) < 2), log_pos (by norm_num : (1 : ℝ) < 3),
      le_max_left (0 : ℝ) (log 3 + budget q)]
  have hpos_r : 0 < rA + rJ := by nlinarith only [hsl2, hz0R]
  have hpos_r' : 0 < rA + rJ - 1 / 3 := by nlinarith only [hsl1, hz0R]
  have hsl1_z : 0 < (rA + rJ - 1 / 3) * (z : ℝ) := by nlinarith only [hsl1, hzR, hpos_r']
  have hsl2_z : 0 < (rA + rJ) * (z : ℝ) := by nlinarith only [hsl2, hzR, hpos_r]
  have hlarge : c ^ z ≤ 2 * U ^ K ∨ c ^ z ≤ 2 * V ^ s := by omega
  have hstep : ∀ {A_b A_e J_b J_e : ℕ},
      PythPrim A_b J_b c → z ≤ A_e → z ≤ J_e →
      A_b ^ A_e + J_b ^ J_e = c ^ z → c ^ z ≤ 2 * A_b ^ A_e → log (c : ℝ) ≤ B := by
    intro A_b A_e J_b J_e hpp hAe hJe hsum hhalf
    have hps : PrimitiveSum (A_b ^ A_e) (c ^ z) (J_b ^ J_e) := (prim_primSum hpp hsum).bac
    have hC2 : (J_b ^ J_e).factorization 2 ≠ 1 :=
      coprime_factor_pow_fact_two_ne_one (V := J_b) (V1 := 1) (V2 := J_b) (s := J_e)
        (by norm_num) hpp.2.1 (by simp) (one_mul J_b) (pyth_leg_fact_two_ne_one hpp).2
    have hlA0 : primeSum (lossAtOpt q true rA (A_b ^ A_e)) = 0 :=
      lossAtOpt_zero_of_full hq hz4 ((Full.pow hpp.1 A_e).mono hAe)
        (hrA.trans (optRate_mono hq hz04 hz0le))
    have hlJ0 : primeSum (lossAtOpt q false rJ (c ^ z)) = 0 :=
      lossAtOpt_zero_of_full hq hz4 (Full.pow hpp.2.2.1 z)
        (hrJ.trans (optRate_mono hq hz04 hz0le))
    have hlC0 : primeSum (lossAtC (J_b ^ J_e)) = 0 :=
      primeSum_lossAtC_pow_ge_three (by omega)
    have hg := degreeSixQ_of_global_opt gH hps hC2 hq (i := rA) (j := rJ)
    rw [hlA0, hlJ0, hlC0, sub_zero, sub_zero, sub_zero] at hg
    have hcz_pos : (0 : ℝ) < ((c ^ z : ℕ) : ℝ) := by exact_mod_cast pow_pos hpp.2.2.1 z
    have hAb_pos : (0 : ℝ) < ((A_b ^ A_e : ℕ) : ℝ) := by exact_mod_cast pow_pos hpp.1 A_e
    have hlogA : (z : ℝ) * log (c : ℝ) - log 2 ≤ log ((A_b ^ A_e : ℕ) : ℝ) := by
      have h1 : ((c ^ z : ℕ) : ℝ) ≤ 2 * ((A_b ^ A_e : ℕ) : ℝ) := by exact_mod_cast hhalf
      have h2 := Real.log_le_log hcz_pos h1
      rw [log_pow_eq c z, Real.log_mul (by norm_num) hAb_pos.ne'] at h2
      linarith
    have hht : logHt (A_b ^ A_e) (c ^ z) (J_b ^ J_e) = (z : ℝ) * log (c : ℝ) := by
      unfold logHt; rw [show max (A_b ^ A_e) (max (c ^ z) (J_b ^ J_e)) = c ^ z by omega, log_pow_eq]
    rw [log_pow_eq c z, hht] at hg
    have hcomb : (rA + rJ) * (z : ℝ) * log (c : ℝ) ≤
        max ((z : ℝ) * log (c : ℝ) / 3) 10 + oh + rA * (69316 / 100000) := by
      nlinarith only [hg, hlogA, hoh, hrA_nn, prim_log_2]
    have hnum_nn : 0 ≤ oh + rA * (69316 / 100000) := by nlinarith only [hoh_nn, hrA_nn]
    by_cases hcase : (z : ℝ) * log (c : ℝ) / 3 ≤ 10
    · have h1 : log (c : ℝ) ≤ 30 / (z : ℝ) := by
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < z)]; linarith
      have h2 : log (c : ℝ) ≤ (10 + oh + rA * (69316 / 100000)) / ((rA + rJ) * (z : ℝ)) := by
        rw [le_div_iff₀ hsl2_z]; rw [max_eq_right hcase] at hcomb; linarith
      refine (le_min h1 h2).trans ((min_le_min ?_ ?_).trans hB2)
      · exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hzR
      · exact div_le_div_of_nonneg_left (by linarith) hsl2 (by nlinarith only [hzR, hpos_r])
    · push Not at hcase
      have h1 : log (c : ℝ) ≤ (oh + rA * (69316 / 100000)) / ((rA + rJ - 1 / 3) * (z : ℝ)) := by
        rw [le_div_iff₀ hsl1_z]; rw [max_eq_left hcase.le] at hcomb; linarith
      exact h1.trans ((div_le_div_of_nonneg_left hnum_nn hsl1 (by nlinarith only [hzR, hpos_r'])).trans hB1)
  rcases hlarge with h1 | h2
  · exact hstep hp hKz.le hs_ge heq h1
  · exact hstep ⟨hp.2.1, hp.1, hp.2.2.1, hp.2.2.2.1.symm, by linarith [hp.2.2.2.2]⟩
      hs_ge hKz.le (by linarith [heq]) h2

private lemma prim_eps_log_bound {U V c K z s : ℕ}
    (hp : PythPrim U V c) (hsz : s < z) (heq : U ^ K + V ^ s = c ^ z) :
    (z : ℝ) * log (c : ℝ) - log ((5 ^ (z - s) : ℝ) / ((5 ^ (z - s) : ℝ) - 1)) ≤
      log ((U ^ K : ℕ) : ℝ) := by
  have ⟨_, _, hc5, _, _, hVc⟩ := pyth_bounds hp
  have hVs_le : 5 ^ (z - s) * V ^ s ≤ c ^ z := by
    calc 5 ^ (z - s) * V ^ s ≤ c ^ (z - s) * c ^ s :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hc5 _) (Nat.pow_le_pow_left hVc.le _)
      _ = c ^ z := by rw [← pow_add, Nat.sub_add_cancel hsz.le]
  have hpos : (0 : ℝ) < (5 ^ (z - s) : ℝ) - 1 := by
    have : (5 : ℝ) ≤ (5 : ℝ) ^ (z - s) := by
      calc (5 : ℝ) = (5 : ℝ) ^ 1 := by norm_num
        _ ≤ (5 : ℝ) ^ (z - s) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hineq : ((5 ^ (z - s) : ℝ) - 1) / (5 ^ (z - s) : ℝ) * ((c ^ z : ℕ) : ℝ) ≤ ((U ^ K : ℕ) : ℝ) := by
    have h1 : (5 ^ (z - s) : ℝ) * ((V ^ s : ℕ) : ℝ) ≤ ((c ^ z : ℕ) : ℝ) := by exact_mod_cast hVs_le
    have h2 : ((U ^ K : ℕ) : ℝ) + ((V ^ s : ℕ) : ℝ) = ((c ^ z : ℕ) : ℝ) := by exact_mod_cast heq
    have h5p : (0 : ℝ) < (5 ^ (z - s) : ℝ) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ h5p]
    have h3 : (5 ^ (z - s) : ℝ) * ((U ^ K : ℕ) : ℝ) + (5 ^ (z - s) : ℝ) * ((V ^ s : ℕ) : ℝ) =
        (5 ^ (z - s) : ℝ) * ((c ^ z : ℕ) : ℝ) := by
      linear_combination (5 ^ (z - s) : ℝ) * h2
    linarith
  have hlog := Real.log_le_log (by positivity) hineq
  rw [Real.log_mul (by positivity) (by positivity), log_pow_eq] at hlog
  have hinv : log (((5 ^ (z - s) : ℝ) - 1) / (5 ^ (z - s) : ℝ)) =
      -log ((5 ^ (z - s) : ℝ) / ((5 ^ (z - s) : ℝ) - 1)) := by
    rw [← Real.log_inv, inv_div]
  linarith

private lemma prim_lossC_bound {V c s : ℕ} (hV : 0 < V) (hVc : V < c) :
    (s = 1 → primeSum (lossAtC (V ^ s)) ≤ (2 / 3) * log (c : ℝ)) ∧
    (s = 2 → primeSum (lossAtC (V ^ s)) ≤ (1 / 3) * log (c : ℝ)) ∧
    (3 ≤ s → primeSum (lossAtC (V ^ s)) ≤ 0 * log (c : ℝ)) := by
  have hlogV : log (V : ℝ) ≤ log (c : ℝ) :=
    Real.log_le_log (by exact_mod_cast hV) (by exact_mod_cast hVc.le)
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; simp only [pow_one]
    exact (primeSum_lossAtC_pow_one V).trans (by linarith)
  · rintro rfl
    exact (primeSum_lossAtC_pow_two V).trans (by linarith)
  · intro hs3; simp [primeSum_lossAtC_pow_ge_three hs3]

/-- Bound `primeSum (lossAtOpt q side r_val (U^K * n^(K-z))) ≤ α1 * log V1` using the exact
    valuation relation `V1^s' = n^r'`. -/
private lemma scaled_lossAtOpt_le {a b c n K z s U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n)
    (hr : ScaledReduced a b c n K z s U V1 V2)
    {q r_val α1 : ℝ} {side : Bool}
    (hq : 1 < q) (hK4 : 4 ≤ K) (hr_le : r_val ≤ optRate q side K) (hα1 : 0 ≤ α1)
    (hstep : ∀ k : ℕ, 1 ≤ k →
      let d0 := Nat.gcd s (z - s)
      rawLoss q side r_val ((K - z) * (s / d0) * k) ≤ α1 * ((k * ((z - s) / d0) : ℕ) : ℝ)) :
    primeSum (lossAtOpt q side r_val (U ^ K * n ^ (K - z))) ≤ α1 * log (V1 : ℝ) := by
  have hps := scaled_primSum hp hn hr
  have hU_pos : 0 < U := by rcases hr.uv_perm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hp.1; exact hp.2.1]
  have hn_cop_U : n.Coprime U := by
    apply Nat.coprime_of_dvd
    intro p pp hpn hpU
    have hV1p : p ∣ V1 := by
      have : p ∣ n ^ (z - s) := dvd_pow hpn (by have := hr.hs_lt_z; omega)
      rw [← hr.hV1_eq] at this
      exact pp.dvd_of_dvd_pow this
    rcases hr.uv_perm with ⟨rfl, hmul⟩ | ⟨rfl, hmul⟩
    · exact pp.not_dvd_one (hp.2.2.2.1.gcd_eq_one ▸ Nat.dvd_gcd hpU (hmul ▸ dvd_mul_of_dvd_left hV1p _))
    · exact pp.not_dvd_one (hp.2.2.2.1.symm.gcd_eq_one ▸ Nat.dvd_gcd hpU (hmul ▸ dvd_mul_of_dvd_left hV1p _))
  set d0 := Nat.gcd s (z - s)
  set s' := s / d0
  set r' := (z - s) / d0
  have hd0_pos : 0 < d0 := Nat.gcd_pos_of_pos_left _ (by have := hr.hs_pos; omega)
  have hcop_sr : s'.Coprime r' := Nat.coprime_div_gcd_div_gcd hd0_pos
  have hpow' : V1 ^ s' = n ^ r' := by
    have hs_eq : s = s' * d0 := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    have hr_eq : z - s = r' * d0 := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
    have h1 : (V1 ^ s') ^ d0 = (n ^ r') ^ d0 := by
      rw [← pow_mul, ← pow_mul, ← hs_eq, ← hr_eq, hr.hV1_eq]
    exact (Nat.pow_left_inj hd0_pos.ne').mp h1
  refine primeSum_le_mul_log (lossAtOpt_fin q side r_val _) fun p => ?_
  by_cases hpn : p.val ∣ n
  · have hnU : ¬ p.val ∣ U := fun hpu => p.property.not_dvd_one (hn_cop_U.gcd_eq_one ▸ Nat.dvd_gcd hpn hpu)
    have hfact_eq : (U ^ K * n ^ (K - z)).factorization p.val = (K - z) * n.factorization p.val := by
      rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd hnU, mul_zero, zero_add,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hrel : s' * V1.factorization p.val = r' * n.factorization p.val := by
      have h1 := congrArg (fun x => x.factorization p.val) hpow'
      simpa only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] using h1
    have hsdvd : s' ∣ n.factorization p.val :=
      hcop_sr.dvd_of_dvd_mul_left ⟨V1.factorization p.val, hrel.symm⟩
    obtain ⟨k, hk_eq⟩ := hsdvd
    have hs'_pos : 0 < s' := Nat.div_pos (Nat.le_of_dvd (by have := hr.hs_pos; omega) (Nat.gcd_dvd_left _ _)) hd0_pos
    have hk_pos : 1 ≤ k := by
      have : 1 ≤ n.factorization p.val := p.property.factorization_pos_of_dvd (by omega) hpn
      nlinarith only [hk_eq, this]
    have hV1_f : V1.factorization p.val = k * r' := by
      have h1 : s' * V1.factorization p.val = s' * (k * r') := by
        rw [hrel, hk_eq]; ring
      exact Nat.eq_of_mul_eq_mul_left hs'_pos h1
    unfold lossAtOpt
    rw [hfact_eq, hk_eq, hV1_f, show (K - z) * (s' * k) = (K - z) * s' * k by ring]
    exact hstep k hk_pos
  · by_cases hpU : p.val ∣ U
    · have hfact_ge : K ≤ (U ^ K * n ^ (K - z)).factorization p.val := by
        rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have : 1 ≤ U.factorization p.val := p.property.factorization_pos_of_dvd hU_pos.ne' hpU
        nlinarith only [this]
      have hm4 : 4 ≤ (U ^ K * n ^ (K - z)).factorization p.val := hK4.trans hfact_ge
      have hrate : r_val ≤ optRate q side ((U ^ K * n ^ (K - z)).factorization p.val) :=
        hr_le.trans (optRate_mono hq hK4 hfact_ge)
      have hnp : (r_val - optRate q side ((U ^ K * n ^ (K - z)).factorization p.val)) *
          ((U ^ K * n ^ (K - z)).factorization p.val : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
      unfold lossAtOpt rawLoss
      rw [if_neg (by omega), if_pos hm4, max_eq_left hnp]
      positivity
    · have hnd : ¬ p.val ∣ U ^ K * n ^ (K - z) := by
        intro hd
        rcases p.property.dvd_mul.mp hd with h1 | h2
        · exact hpU (p.property.dvd_of_dvd_pow h1)
        · exact hpn (p.property.dvd_of_dvd_pow h2)
      rw [lossAtOpt_of_zero (Nat.factorization_eq_zero_of_not_dvd hnd)]
      positivity

private lemma scaled_loss_le_of_uniform' {a b c n K z s U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n)
    (hr : ScaledReduced a b c n K z s U V1 V2)
    {q r_val α : ℝ} {side : Bool}
    (hq : 1 < q) (hK4 : 4 ≤ K) (hr_le : r_val ≤ optRate q side K) (hα : 0 ≤ α)
    (hunif : ∀ m : ℕ, 1 ≤ m → rawLoss q side r_val m ≤ α) :
    primeSum (lossAtOpt q side r_val (U ^ K * n ^ (K - z))) ≤ α * log (V1 : ℝ) := by
  refine scaled_lossAtOpt_le hp hn hr hq hK4 hr_le hα fun k hk => ?_
  have hs'_pos : 0 < s / Nat.gcd s (z - s) :=
    Nat.div_pos (Nat.le_of_dvd (by have := hr.hs_pos; omega) (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ (by have := hr.hs_pos; omega))
  have hr'_pos : 0 < (z - s) / Nat.gcd s (z - s) :=
    Nat.div_pos (Nat.le_of_dvd (by have := hr.hs_lt_z; omega) (Nat.gcd_dvd_right _ _))
      (Nat.gcd_pos_of_pos_left _ (by have := hr.hs_pos; omega))
  have hm1 : 1 ≤ (K - z) * (s / Nat.gcd s (z - s)) * k := by
    have hKz1 : 1 ≤ K - z := by have := hr.hz_lt_K; omega
    exact Nat.mul_pos (Nat.mul_pos hKz1 hs'_pos) (by omega)
  have hkr1 : (1 : ℝ) ≤ ((k * ((z - s) / Nat.gcd s (z - s)) : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ k * ((z - s) / Nat.gcd s (z - s)) by nlinarith only [hk, hr'_pos])
  exact (hunif _ hm1).trans (by nlinarith only [hkr1, hα])

private lemma scaled_hex_core {a b c n K z s U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n)
    (hr : ScaledReduced a b c n K z s U V1 V2)
    (orient : Bool) {q rA rJ oh α B : ℝ}
    (hq : 1 < q) (hz4 : 4 ≤ z)
    (hoh : overheadQ q ≤ oh)
    (hrA_nn : 0 ≤ rA) (hrJ_nn : 0 ≤ rJ)
    (hr_A : ¬ orient → rA ≤ optRate q true z)
    (hr_J : orient → rJ ≤ optRate q false z)
    (hl_J : ¬ orient → primeSum (lossAtOpt q false rJ (U ^ K * n ^ (K - z))) +
      primeSum (lossAtC (V2 ^ s)) ≤ α * log (c : ℝ))
    (hl_A : orient → primeSum (lossAtOpt q true rA (U ^ K * n ^ (K - z))) +
      primeSum (lossAtC (V2 ^ s)) ≤ α * log (c : ℝ))
    (hsl1 : 0 < (rA + rJ - 1 / 3) * (z : ℝ) - α)
    (hsl2 : 0 < (rA + rJ) * (z : ℝ) - α)
    (hB1 : (oh + (if orient then rA else rJ) * (22315 / 100000)) /
      ((rA + rJ - 1 / 3) * (z : ℝ) - α) ≤ B)
    (hB2 : min (30 / (z : ℝ)) ((10 + oh + (if orient then rA else rJ) * (22315 / 100000)) /
      ((rA + rJ) * (z : ℝ) - α)) ≤ B) :
    log (c : ℝ) ≤ B := by
  have ⟨_, _, hc5, _, hac, hbc⟩ := pyth_bounds hp
  have hps0 := scaled_primSum hp hn hr
  have hV_mul : V1 * V2 = a ∨ V1 * V2 = b := by
    rcases hr.uv_perm with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inr h; exact Or.inl h]
  have hV_lt_c : V1 * V2 < c := by rcases hV_mul with h | h <;> rw [h] <;> assumption
  have hV2_lt_c : V2 < c := lt_of_le_of_lt (Nat.le_mul_of_pos_left V2 (by have := hr.hV1_gt; omega)) hV_lt_c
  have hlog_U : (z : ℝ) * log (c : ℝ) - log (5 / 4 : ℝ) ≤ log ((U ^ K * n ^ (K - z) : ℕ) : ℝ) := by
    have hV2s : 5 * V2 ^ s ≤ c ^ z := by
      calc 5 * V2 ^ s ≤ c * c ^ (z - 1) :=
            Nat.mul_le_mul hc5 (calc V2 ^ s ≤ c ^ s := Nat.pow_le_pow_left hV2_lt_c.le _
              _ ≤ c ^ (z - 1) := Nat.pow_le_pow_right (by omega) (by have := hr.hs_lt_z; omega))
        _ = c ^ z := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hineq : (4 / 5 : ℝ) * ((c ^ z : ℕ) : ℝ) ≤ ((U ^ K * n ^ (K - z) : ℕ) : ℝ) := by
      have h1 : (5 : ℝ) * ((V2 ^ s : ℕ) : ℝ) ≤ ((c ^ z : ℕ) : ℝ) := by exact_mod_cast hV2s
      have h2 : ((U ^ K * n ^ (K - z) : ℕ) : ℝ) + ((V2 ^ s : ℕ) : ℝ) = ((c ^ z : ℕ) : ℝ) := by
        exact_mod_cast hr.heq
      linarith
    have hlog := Real.log_le_log (by positivity) hineq
    rw [Real.log_mul (by norm_num) (by positivity), log_pow_eq] at hlog
    have : log (4 / 5 : ℝ) = -log (5 / 4 : ℝ) := by rw [← Real.log_inv]; norm_num
    linarith
  have hC2 : (V2 ^ s).factorization 2 ≠ 1 := by
    have ⟨ha2, hb2⟩ := pyth_leg_fact_two_ne_one hp
    rcases hr.uv_perm with ⟨_, hmul⟩ | ⟨_, hmul⟩
    · exact coprime_factor_pow_fact_two_ne_one (by have := hr.hV1_gt; omega) hr.hV2_pos hr.cop_V1_V2 hmul hb2
    · exact coprime_factor_pow_fact_two_ne_one (by have := hr.hV1_gt; omega) hr.hV2_pos hr.cop_V1_V2 hmul ha2
  have finish : ∀ (er : ℝ),
      ((rA + rJ) * (z : ℝ) - α) * log (c : ℝ) ≤
        max ((z : ℝ) * log (c : ℝ) / 3) 10 + oh + er * log (5 / 4 : ℝ) →
      (er = if orient then rA else rJ) → log (c : ℝ) ≤ B := by
    intro er hcomb her
    subst her
    have her_nn : 0 ≤ (if orient then rA else rJ) := by split_ifs <;> assumption
    have hcomb' : ((rA + rJ) * (z : ℝ) - α) * log (c : ℝ) ≤
        max ((z : ℝ) * log (c : ℝ) / 3) 10 + oh + (if orient then rA else rJ) * (22315 / 100000) := by
      nlinarith only [hcomb, prim_log_5_4, her_nn]
    by_cases hcase : (z : ℝ) * log (c : ℝ) / 3 ≤ 10
    · have h1 : log (c : ℝ) ≤ 30 / (z : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast (show 0 < z by omega) : (0 : ℝ) < z)]; linarith
      have h2 : log (c : ℝ) ≤ (10 + oh + (if orient then rA else rJ) * (22315 / 100000)) /
          ((rA + rJ) * (z : ℝ) - α) := by
        rw [le_div_iff₀ hsl2]; rw [max_eq_right hcase] at hcomb'; linarith
      exact (le_min h1 h2).trans hB2
    · push Not at hcase
      have h1 : log (c : ℝ) ≤ (oh + (if orient then rA else rJ) * (22315 / 100000)) /
          ((rA + rJ - 1 / 3) * (z : ℝ) - α) := by
        rw [le_div_iff₀ hsl1]; rw [max_eq_left hcase.le] at hcomb'; linarith
      exact h1.trans hB1
  cases orient
  · have hlA0 : primeSum (lossAtOpt q true rA (c ^ z)) = 0 :=
      lossAtOpt_zero_of_full hq hz4 (Full.pow hp.2.2.1 z) (hr_A (by simp))
    have hg := degreeSixQ_of_global_opt gH hps0 hC2 hq (i := rA) (j := rJ)
    rw [hlA0, sub_zero] at hg
    have hht : logHt (c ^ z) (U ^ K * n ^ (K - z)) (V2 ^ s) = (z : ℝ) * log (c : ℝ) := by
      unfold logHt; rw [show max (c ^ z) (max (U ^ K * n ^ (K - z)) (V2 ^ s)) = c ^ z by have := hr.heq; omega, log_pow_eq]
    rw [log_pow_eq, hht] at hg
    refine finish rJ ?_ (by simp)
    have hl := hl_J (by simp)
    nlinarith only [hg, hl, hlog_U, hoh, hrJ_nn]
  · have hlJ0 : primeSum (lossAtOpt q false rJ (c ^ z)) = 0 :=
      lossAtOpt_zero_of_full hq hz4 (Full.pow hp.2.2.1 z) (hr_J (by simp))
    have hg := degreeSixQ_of_global_opt gH hps0.bac hC2 hq (i := rA) (j := rJ)
    rw [hlJ0, sub_zero] at hg
    have hht : logHt (U ^ K * n ^ (K - z)) (c ^ z) (V2 ^ s) = (z : ℝ) * log (c : ℝ) := by
      unfold logHt; rw [show max (U ^ K * n ^ (K - z)) (max (c ^ z) (V2 ^ s)) = c ^ z by have := hr.heq; omega, log_pow_eq]
    rw [log_pow_eq, hht] at hg
    refine finish rA ?_ (by simp)
    have hl := hl_A (by simp)
    nlinarith only [hg, hl, hlog_U, hoh, hrA_nn]

private lemma scaled_loss_sum_le_max {a b c n K z s U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hr : ScaledReduced a b c n K z s U V1 V2)
    {q r_val α1 α2 α : ℝ} {side : Bool}
    (h1 : primeSum (lossAtOpt q side r_val (U ^ K * n ^ (K - z))) ≤ α1 * log (V1 : ℝ))
    (hα1 : α1 ≤ α) (hα2 : α2 ≤ α) (hα0 : 0 ≤ α)
    (hV2_coeff : primeSum (lossAtC (V2 ^ s)) ≤ α2 * log (V2 : ℝ)) :
    primeSum (lossAtOpt q side r_val (U ^ K * n ^ (K - z))) +
      primeSum (lossAtC (V2 ^ s)) ≤ α * log (c : ℝ) := by
  have hlogV1 : 0 ≤ log (V1 : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ V1 by have := hr.hV1_gt; omega))
  have hlogV2 : 0 ≤ log (V2 : ℝ) := Real.log_nonneg (by exact_mod_cast hr.hV2_pos)
  have hV_lt_c : V1 * V2 < c := by
    have ⟨_, _, _, _, hac, hbc⟩ := pyth_bounds hp
    rcases hr.uv_perm with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> assumption
  have hV1_pos : (0 : ℝ) < (V1 : ℝ) := by exact_mod_cast (show 0 < V1 by have := hr.hV1_gt; omega)
  have hV2_pos : (0 : ℝ) < (V2 : ℝ) := by exact_mod_cast hr.hV2_pos
  have hlog_sum : log (V1 : ℝ) + log (V2 : ℝ) ≤ log (c : ℝ) := by
    rw [← Real.log_mul hV1_pos.ne' hV2_pos.ne']
    exact Real.log_le_log (mul_pos hV1_pos hV2_pos) (by exact_mod_cast hV_lt_c.le)
  nlinarith only [h1, hV2_coeff, hα1, hα2, hα0, hlogV1, hlogV2, hlog_sum]

private lemma lossC_V2_coeff {V2 s : ℕ} (hV2 : 0 < V2) :
    primeSum (lossAtC (V2 ^ s)) ≤ (if s = 1 then (2 : ℝ) / 3 else if s = 2 then 1 / 3 else 0) * log (V2 : ℝ) := by
  split_ifs with h1 h2
  · subst h1; simpa only [pow_one] using primeSum_lossAtC_pow_one V2
  · subst h2; exact primeSum_lossAtC_pow_two V2
  · by_cases hs0 : s = 0
    · subst hs0; simp [primeSum, lossAtC, lossC]
    · simp [primeSum_lossAtC_pow_ge_three (show 3 ≤ s by omega)]

private lemma le_optRate_of {q r : ℝ} {s : Bool} {m : ℕ}
    (h1 : 2 * r ≤ 1 - 2 / (m : ℝ))
    (h2 : 2 * r ≤ score q (hex.weightLog s) 1 (1 - 2 / (m : ℝ))) :
    r ≤ optRate q s m := by
  unfold optRate; have := le_min h1 h2; linarith

private lemma le_optRate_of_le {q r : ℝ} {s : Bool} {m0 m : ℕ}
    (hq : 1 < q) (hm0 : 4 ≤ m0) (hmn : m0 ≤ m)
    (h1 : 2 * r ≤ 1 - 2 / (m0 : ℝ))
    (h2 : 2 * r ≤ score q (hex.weightLog s) 1 (1 - 2 / (m0 : ℝ))) :
    r ≤ optRate q s m :=
  (le_optRate_of h1 h2).trans (optRate_mono hq hm0 hmn)

private lemma uniform_h4_of {q : ℝ}
    (h1 : score q (hex.weightLog false) 1 1 - 1 / 3 ≤ 1 - 2 / (4 : ℝ))
    (h2 : score q (hex.weightLog false) 1 1 - 1 / 3 ≤ score q (hex.weightLog false) 1 (1 - 2 / (4 : ℝ))) :
    4 * (score q (hex.weightLog false) 1 1 / 2 - optRate q false 4) ≤ 2 / 3 := by
  have hopt : score q (hex.weightLog false) 1 1 / 2 - 1 / 6 ≤ optRate q false 4 :=
    le_optRate_of (by push_cast; linarith) (by push_cast; linarith)
  linarith

private lemma rawLoss_ge4_le {q r_val B : ℝ} {s : Bool} {m : ℕ}
    (hm4 : 4 ≤ m) (hB : 0 ≤ B)
    (h1 : 2 * (r_val - B / (m : ℝ)) ≤ 1 - 2 / (m : ℝ))
    (h2 : 2 * (r_val - B / (m : ℝ)) ≤ score q (hex.weightLog s) 1 (1 - 2 / (m : ℝ))) :
    rawLoss q s r_val m ≤ B := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hopt : r_val - B / (m : ℝ) ≤ optRate q s m := le_optRate_of h1 h2
  have hmul : (r_val - optRate q s m) * (m : ℝ) ≤ B := by
    have : r_val - optRate q s m ≤ B / (m : ℝ) := by linarith
    calc (r_val - optRate q s m) * (m : ℝ) ≤ (B / (m : ℝ)) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right this hm0.le
      _ = B := div_mul_cancel₀ B hm0.ne'
  unfold rawLoss; rw [if_neg (by omega), if_pos hm4]; exact max_le hB hmul

private lemma rawLoss_lt4_le {q r_val B : ℝ} {s : Bool} {m : ℕ}
    (hm1 : 1 ≤ m) (hm3 : m ≤ 3)
    (h : r_val * (m : ℝ) + (if m = 1 then 1 / 2 else 0) ≤ B) :
    rawLoss q s r_val m ≤ B := by
  unfold rawLoss; rw [if_neg (by omega), if_neg (by omega)]; exact h

/-! ## 4. Complete `n = 1` Analytic Theorems (using `globalHeight`) -/

private lemma prim_eps_18 : log (((5 : ℝ) ^ 18) / ((5 : ℝ) ^ 18 - 1)) ≤ 2 / 100000 := (Real.log_le_sub_one_of_pos (by positivity)).trans (by norm_num)
private lemma prim_eps_16 : log (((5 : ℝ) ^ 16) / ((5 : ℝ) ^ 16 - 1)) ≤ 2 / 100000 := (Real.log_le_sub_one_of_pos (by positivity)).trans (by norm_num)
private lemma prim_eps_10 : log (((5 : ℝ) ^ 10) / ((5 : ℝ) ^ 10 - 1)) ≤ 2 / 100000 := (Real.log_le_sub_one_of_pos (by positivity)).trans (by norm_num)
private lemma prim_eps_9  : log (((5 : ℝ) ^ 9) / ((5 : ℝ) ^ 9 - 1)) ≤ 2 / 100000 := (Real.log_le_sub_one_of_pos (by positivity)).trans (by norm_num)
private lemma prim_eps_8  : log (((5 : ℝ) ^ 8) / ((5 : ℝ) ^ 8 - 1)) ≤ 4 / 1000000 := (Real.log_le_sub_one_of_pos (by positivity)).trans (by norm_num)
private lemma prim_eps_7  : log (((5 : ℝ) ^ 7) / ((5 : ℝ) ^ 7 - 1)) ≤ 14 / 1000000 := (Real.log_le_sub_one_of_pos (by positivity)).trans (by norm_num)
private lemma prim_eps_6  : log (((5 : ℝ) ^ 6) / ((5 : ℝ) ^ 6 - 1)) ≤ 8 / 100000 := (Real.log_le_sub_one_of_pos (by positivity)).trans (by norm_num)
private lemma prim_eps_5  : log (((5 : ℝ) ^ 5) / ((5 : ℝ) ^ 5 - 1)) ≤ 322 / 1000000 := (Real.log_le_sub_one_of_pos (by positivity)).trans (by norm_num)
private lemma prim_eps_3  : log (((5 : ℝ) ^ 3) / ((5 : ℝ) ^ 3 - 1)) ≤ 81 / 10000 := (Real.log_le_sub_one_of_pos (by positivity)).trans (by norm_num)
private lemma prim_eps_1  : log ((5 ^ 1 : ℝ) / ((5 ^ 1 : ℝ) - 1)) ≤ 22316 / 100000 := by simp only [pow_one]; beal_num

private lemma eps_mono_pow {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    log ((5 ^ b : ℝ) / ((5 ^ b : ℝ) - 1)) ≤ log ((5 ^ a : ℝ) / ((5 ^ a : ℝ) - 1)) := by
  have h5a : (5 : ℝ) ≤ (5 : ℝ) ^ a := by
    calc (5 : ℝ) = (5 : ℝ) ^ 1 := by norm_num
      _ ≤ (5 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hle : (5 : ℝ) ^ a ≤ (5 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) hab
  have h5b_pos : (0 : ℝ) < (5 : ℝ) ^ b - 1 := by linarith
  have h5a_pos : (0 : ℝ) < (5 : ℝ) ^ a - 1 := by linarith
  apply Real.log_le_log (div_pos (by positivity) h5b_pos)
  rw [div_le_div_iff₀ h5b_pos h5a_pos]
  nlinarith only [hle]

/-- Unconditional (modulo `openai/math`) elimination of primitive `z ≥ 19` for ALL `s ≥ 1`. -/
theorem primitive_z_ge_19_elim {U V c K z s : ℕ}
    (hp : PythPrim U V c) (hz19 : 19 ≤ z) (hKz : z < K) (hs1 : 1 ≤ s)
    (heq : U ^ K + V ^ s = c ^ z) : False := by
  have ⟨_, _, hc5, _, _, hVc⟩ := pyth_bounds hp
  have hq : (1 : ℝ) < 19 / 5 := by norm_num
  have hoh : overheadQ (19 / 5) ≤ 229472 / 100000 := by
    simp only [overheadQ, budget]; beal_num
  have hlogc_ge : log (5 : ℝ) ≤ log (c : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hc5)
  have hlog5 : (16094 : ℝ) / 10000 ≤ log (5 : ℝ) := by beal_num
  have hlc_le : log (c : ℝ) ≤ 160 / 100 := by
    by_cases hsz : s < z
    · by_cases hs_eq1 : s = 1
      · subst hs_eq1
        have hrA : (31108 : ℝ) / 100000 ≤ optRate (19 / 5) true (19 + 1) :=
          le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
        have hrJ : (15032 : ℝ) / 100000 ≤ optRate (19 / 5) false 19 :=
          le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
        exact prim_hex_logc_bound hp (by norm_num) hz19 hKz (by omega) hsz heq (eps_log := 2 / 100000) (B := 160 / 100) hq
          hrA hrJ hoh ((prim_lossC_bound (s := 1) hp.2.1 hVc).1 rfl) (by norm_num)
          ((prim_eps_log_bound hp hsz heq).trans' (by linarith [eps_mono_pow (by omega : 1 ≤ 18) (by omega : 18 ≤ z - 1), prim_eps_18]))
          (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
      · by_cases hs_eq2 : s = 2
        · subst hs_eq2
          have hrA : (31072 : ℝ) / 100000 ≤ optRate (19 / 5) true (19 + 1) :=
            le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
          have hrJ : (14999 : ℝ) / 100000 ≤ optRate (19 / 5) false 19 :=
            le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
          exact prim_hex_logc_bound hp (by norm_num) hz19 hKz (by omega) hsz heq (eps_log := 2 / 100000) (B := 160 / 100) hq
            hrA hrJ hoh ((prim_lossC_bound (s := 2) hp.2.1 hVc).2.1 rfl) (by norm_num)
            ((prim_eps_log_bound hp hsz heq).trans' (by linarith [eps_mono_pow (by omega : 1 ≤ 16) (by omega : 16 ≤ z - 2), prim_eps_16]))
            (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
        · have hs3 : 3 ≤ s := by omega
          have hrA : (31072 : ℝ) / 100000 ≤ optRate (19 / 5) true (19 + 1) :=
            le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
          have hrJ : (14999 : ℝ) / 100000 ≤ optRate (19 / 5) false 19 :=
            le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
          exact prim_hex_logc_bound hp (by norm_num) hz19 hKz hs1 hsz heq (eps_log := 22316 / 100000) (B := 160 / 100) hq
            hrA hrJ hoh ((prim_lossC_bound (s := s) hp.2.1 hVc).2.2 hs3) (by norm_num)
            ((prim_eps_log_bound hp hsz heq).trans' (by linarith [eps_mono_pow (by omega : 1 ≤ 1) (by omega : 1 ≤ z - s), prim_eps_1]))
            (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
    · push Not at hsz
      have hrA : (31029 : ℝ) / 100000 ≤ optRate (19 / 5) true 19 :=
        le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
      have hrJ : (14999 : ℝ) / 100000 ≤ optRate (19 / 5) false 19 :=
        le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
      exact prim_hex_logc_bound_large_s hp (by norm_num) hz19 hKz hsz heq hq
        hrA hrJ hoh (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
  linarith

/-- Unconditional (modulo `openai/math`) elimination of primitive `z ≥ 18, s ≥ 2`. -/
theorem primitive_z_ge_18_s_ge_2_elim {U V c K z s : ℕ}
    (hp : PythPrim U V c) (hz18 : 18 ≤ z) (hKz : z < K) (hs2 : 2 ≤ s)
    (heq : U ^ K + V ^ s = c ^ z) : False := by
  by_cases hz19 : 19 ≤ z
  · exact primitive_z_ge_19_elim hp hz19 hKz (by omega) heq
  have hz_eq : z = 18 := by omega
  subst hz_eq
  have ⟨_, _, hc5, _, _, hVc⟩ := pyth_bounds hp
  have hq : (1 : ℝ) < 19 / 5 := by norm_num
  have hoh : overheadQ (19 / 5) ≤ 229472 / 100000 := by
    simp only [overheadQ, budget]; beal_num
  have hlog5 : (16094 : ℝ) / 10000 ≤ log (5 : ℝ) := by beal_num
  have hlogc_ge : log (5 : ℝ) ≤ log (c : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hc5)
  have hrA19 : (31072 : ℝ) / 100000 ≤ optRate (19 / 5) true (18 + 1) :=
    le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
  have hrJ18 : (14999 : ℝ) / 100000 ≤ optRate (19 / 5) false 18 :=
    le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
  have hlc_le : log (c : ℝ) ≤ 160 / 100 := by
    by_cases hsz : s < 18
    · by_cases hs_eq2 : s = 2
      · subst hs_eq2
        exact prim_hex_logc_bound hp (by norm_num) le_rfl hKz (by omega) hsz heq (eps_log := 2 / 100000) (B := 160 / 100) hq
          hrA19 hrJ18 hoh ((prim_lossC_bound (s := 2) hp.2.1 hVc).2.1 rfl) (by norm_num)
          ((prim_eps_log_bound hp hsz heq).trans' (by linarith [prim_eps_16]))
          (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
      · have hs3 : 3 ≤ s := by omega
        exact prim_hex_logc_bound hp (by norm_num) le_rfl hKz (by omega) hsz heq (eps_log := 22316 / 100000) (B := 160 / 100) hq
          hrA19 hrJ18 hoh ((prim_lossC_bound (s := s) hp.2.1 hVc).2.2 hs3) (by norm_num)
          ((prim_eps_log_bound hp hsz heq).trans' (by linarith [eps_mono_pow (by omega : 1 ≤ 1) (by omega : 1 ≤ 18 - s), prim_eps_1]))
          (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
    · push Not at hsz
      have hrA18 : (31029 : ℝ) / 100000 ≤ optRate (19 / 5) true 18 :=
        le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
      exact prim_hex_logc_bound_large_s hp (by norm_num) le_rfl hKz hsz heq hq
        hrA18 hrJ18 hoh (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
  linarith

/-- Explicit finite `c` upper bounds for all remaining `n = 1` hex boxes. -/
theorem primitive_hex_c_bounds {U V c K z s : ℕ}
    (hp : PythPrim U V c) (hz5 : 5 ≤ z) (hz18 : z ≤ 18) (hKz : z < K) (hs1 : 1 ≤ s)
    (heq : U ^ K + V ^ s = c ^ z) :
    (s = 1 ∧ z = 8 → c ≤ 4450000) ∧
    (s = 1 ∧ z = 9 → c ≤ 1290) ∧
    (s = 1 ∧ z = 10 → c ≤ 115) ∧
    (s = 1 ∧ 11 ≤ z → c ≤ 35) ∧
    (s = 2 ∧ z = 7 → c ≤ 1520) ∧
    (s = 2 ∧ z = 8 → c ≤ 110) ∧
    (s = 2 ∧ 9 ≤ z → c ≤ 33) ∧
    (3 ≤ s ∧ z = 6 → c ≤ 500) ∧
    (3 ≤ s ∧ 7 ≤ z → c ≤ 75) := by
  have ⟨_, _, _, _, _, hVc⟩ := pyth_bounds hp
  have hprim_box : ∀ (q rA rJ oh eps B : ℝ) (z0 s0 C : ℕ),
      (1 : ℝ) < q → 4 ≤ z0 → z0 ≤ z → s = s0 → s0 < z0 →
      rA ≤ optRate q true (z0 + 1) → rJ ≤ optRate q false z0 →
      overheadQ q ≤ oh →
      log ((5 ^ (z - s0) : ℝ) / ((5 ^ (z - s0) : ℝ) - 1)) ≤ eps →
      0 ≤ eps → 0 ≤ rA →
      (let lc : ℝ := if s0 = 1 then 2 / 3 else if s0 = 2 then 1 / 3 else 0
       0 < (rA + rJ - 1 / 3) * (z0 : ℝ) - lc ∧
       0 < (rA + rJ) * (z0 : ℝ) - lc ∧
       (oh + rA * eps) / ((rA + rJ - 1 / 3) * (z0 : ℝ) - lc) ≤ B ∧
       min (30 / (z0 : ℝ)) ((10 + oh + rA * eps) / ((rA + rJ) * (z0 : ℝ) - lc)) ≤ B) →
      B < log ((C + 1 : ℕ) : ℝ) → c ≤ C := by
    intro q rA rJ oh eps B z0 s0 C hq hz04 hz0le hs_eq hs0z hrA hrJ hoh heps heps_nn hrA0 hb hBC
    subst hs_eq
    set lc : ℝ := if s = 1 then 2 / 3 else if s = 2 then 1 / 3 else 0
    have hloss : primeSum (lossAtC (V ^ s)) ≤ lc * log (c : ℝ) := by
      have hpl := prim_lossC_bound (s := s) hp.2.1 hVc
      dsimp [lc]
      split_ifs with h1 h2
      · exact hpl.1 h1
      · exact hpl.2.1 h2
      · exact hpl.2.2 (by omega)
    have hlc_nn : 0 ≤ lc := by dsimp [lc]; split_ifs <;> norm_num
    have hsz : s < z := lt_of_lt_of_le hs0z hz0le
    have hlogA : (z : ℝ) * log (c : ℝ) - eps ≤ log ((U ^ K : ℕ) : ℝ) :=
      (prim_eps_log_bound hp hsz heq).trans' (by linarith)
    have hlc := prim_hex_logc_bound hp hz04 hz0le hKz hs1 hsz heq hq hrA hrJ hoh hloss hlc_nn
      hlogA heps_nn hrA0 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
    exact le_of_log_lt_log_succ hp.2.2.1 (lt_of_le_of_lt hlc hBC)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    exact hprim_box (71/20) (302801/1000000) (132241/1000000) (2249661/1000000) (14/1000000) (15308/1000) 8 1 4450000
      (by norm_num) (by norm_num) le_rfl rfl (by norm_num)
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (by simp only [overheadQ, budget]; beal_num)
      prim_eps_7 (by norm_num) (by norm_num) (by norm_num [min_le_iff]) (by push_cast; beal_num)
  · rintro ⟨rfl, rfl⟩
    exact hprim_box (69/20) (308410/1000000) (133647/1000000) (2232612/1000000) (4/1000000) (716/100) 9 1 1290
      (by norm_num) (by norm_num) le_rfl rfl (by norm_num)
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (by simp only [overheadQ, budget]; beal_num)
      prim_eps_8 (by norm_num) (by norm_num) (by norm_num [min_le_iff]) (by push_cast; beal_num)
  · rintro ⟨rfl, rfl⟩
    exact hprim_box (67/20) (31327/100000) (13381/100000) (22163/10000) (2/100000) (472/100) 10 1 115
      (by norm_num) (by norm_num) le_rfl rfl (by norm_num)
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (by simp only [overheadQ, budget]; beal_num)
      prim_eps_9 (by norm_num) (by norm_num) (by norm_num [min_le_iff]) (by push_cast; beal_num)
  · rintro ⟨rfl, hz11⟩
    exact hprim_box (33/10) (31647/100000) (13449/100000) (220845/100000) (2/100000) (355/100) 11 1 35
      (by norm_num) (by norm_num) hz11 rfl (by norm_num)
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (by simp only [overheadQ, budget]; beal_num)
      ((eps_mono_pow (by norm_num : 1 ≤ 10) (by omega)).trans prim_eps_10) (by norm_num) (by norm_num)
      (by norm_num [min_le_iff]) (by push_cast; beal_num)
  · rintro ⟨rfl, rfl⟩
    exact hprim_box (71/20) (297990/1000000) (126862/1000000) (2249661/1000000) (322/1000000) (7325/1000) 7 2 1520
      (by norm_num) (by norm_num) le_rfl rfl (by norm_num)
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (by simp only [overheadQ, budget]; beal_num)
      prim_eps_5 (by norm_num) (by norm_num) (by norm_num [min_le_iff]) (by push_cast; beal_num)
  · rintro ⟨rfl, rfl⟩
    exact hprim_box (69/20) (30489/100000) (12988/100000) (223263/100000) (8/100000) (468/100) 8 2 110
      (by norm_num) (by norm_num) le_rfl rfl (by norm_num)
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (by simp only [overheadQ, budget]; beal_num)
      prim_eps_6 (by norm_num) (by norm_num) (by norm_num [min_le_iff]) (by push_cast; beal_num)
  · rintro ⟨rfl, hz9⟩
    exact hprim_box (67/20) (31061/100000) (13107/100000) (22163/10000) (14/1000000) (348/100) 9 2 33
      (by norm_num) (by norm_num) hz9 rfl (by norm_num)
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (by simp only [overheadQ, budget]; beal_num)
      ((eps_mono_pow (by norm_num : 1 ≤ 7) (by omega)).trans prim_eps_7) (by norm_num) (by norm_num)
      (by norm_num [min_le_iff]) (by push_cast; beal_num)
  · rintro ⟨hs3, rfl⟩
    by_cases hsz : s < 6
    · have hq : (1 : ℝ) < 18 / 5 := by norm_num
      have hoh : overheadQ (18 / 5) ≤ 225843 / 100000 := by
        simp only [overheadQ, budget]; beal_num
      have hrA : (29000 : ℝ) / 100000 ≤ optRate (18 / 5) true (6 + 1) :=
        le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
      have hrJ : (11969 : ℝ) / 100000 ≤ optRate (18 / 5) false 6 :=
        le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
      have hlc := prim_hex_logc_bound hp (by norm_num) le_rfl hKz hs1 hsz heq (eps_log := 22316 / 100000) (B := 510 / 100) hq
        hrA hrJ hoh ((prim_lossC_bound (s := s) hp.2.1 hVc).2.2 hs3) (by norm_num)
        ((prim_eps_log_bound hp hsz heq).trans' (by linarith [eps_mono_pow (by norm_num : 1 ≤ 1) (by omega : 1 ≤ 6 - s), prim_eps_1]))
        (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
      exact le_of_log_lt_log_succ hp.2.2.1 (lt_of_le_of_lt hlc (by push_cast; beal_num : (510 : ℝ) / 100 < log ((501 : ℕ) : ℝ)))
    · push Not at hsz
      have hq : (1 : ℝ) < 19 / 5 := by norm_num
      have hoh : overheadQ (19 / 5) ≤ 229472 / 100000 := by
        simp only [overheadQ, budget]; beal_num
      have hrA : (27605 : ℝ) / 100000 ≤ optRate (19 / 5) true 6 :=
        le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
      have hrJ : (12398 : ℝ) / 100000 ≤ optRate (19 / 5) false 6 :=
        le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
      have hlc := prim_hex_logc_bound_large_s hp (by norm_num) le_rfl hKz hsz heq (B := 6215 / 1000) hq
        hrA hrJ hoh (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
      exact le_of_log_lt_log_succ hp.2.2.1 (lt_of_le_of_lt hlc (by push_cast; beal_num : (6215 : ℝ) / 1000 < log ((501 : ℕ) : ℝ)))
  · rintro ⟨hs3, hz7⟩
    by_cases hsz : s < z
    · have hq : (1 : ℝ) < 69 / 20 := by norm_num
      have hoh : overheadQ (69 / 20) ≤ 223263 / 100000 := by
        simp only [overheadQ, budget]; beal_num
      have hrA : (29995 : ℝ) / 100000 ≤ optRate (69 / 20) true (7 + 1) :=
        le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
      have hrJ : (12436 : ℝ) / 100000 ≤ optRate (69 / 20) false 7 :=
        le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
      have hlc := prim_hex_logc_bound hp (by norm_num) hz7 hKz hs1 hsz heq (eps_log := 22316 / 100000) (B := 430 / 100) hq
        hrA hrJ hoh ((prim_lossC_bound (s := s) hp.2.1 hVc).2.2 hs3) (by norm_num)
        ((prim_eps_log_bound hp hsz heq).trans' (by linarith [eps_mono_pow (by norm_num : 1 ≤ 1) (by omega : 1 ≤ z - s), prim_eps_1]))
        (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
      exact le_of_log_lt_log_succ hp.2.2.1 (lt_of_le_of_lt hlc (by push_cast; beal_num : (430 : ℝ) / 100 < log ((76 : ℕ) : ℝ)))
    · push Not at hsz
      have hq : (1 : ℝ) < 18 / 5 := by norm_num
      have hoh : overheadQ (18 / 5) ≤ 225843 / 100000 := by
        simp only [overheadQ, budget]; beal_num
      have hrA : (29000 : ℝ) / 100000 ≤ optRate (18 / 5) true 7 :=
        le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
      have hrJ : (12798 : ℝ) / 100000 ≤ optRate (18 / 5) false 7 :=
        le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
      have hlc := prim_hex_logc_bound_large_s hp (by norm_num) hz7 hKz hsz heq (B := 426 / 100) hq
        hrA hrJ hoh (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
      exact le_of_log_lt_log_succ hp.2.2.1 (lt_of_le_of_lt hlc (by push_cast; beal_num : (426 : ℝ) / 100 < log ((76 : ℕ) : ℝ)))

/-! ## 5. Complete `n ≥ 2` Asymptotic Eliminations (`z ≥ 18`, `z = 7, s = 1`) -/

private lemma scaled_uniform_bound {a b c n K z s U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n)
    (hr : ScaledReduced a b c n K z s U V1 V2)
    {q rA rJ oh B : ℝ} {z0 : ℕ}
    (hq : 1 < q) (hz04 : 4 ≤ z0) (hz0 : z0 ≤ z)
    (hsc1 : score q (hex.weightLog false) 1 1 < 1 / 2)
    (hrinf : score q (hex.weightLog false) 1 1 / 2 ≤ 149 / 1000)
    (h4 : 4 * (score q (hex.weightLog false) 1 1 / 2 - optRate q false 4) ≤ 2 / 3)
    (hrA : rA ≤ optRate q true z0)
    (hrJ : rJ ≤ optRate q false (z0 + 1))
    (hoh : overheadQ q ≤ oh)
    (hrA_nn : 0 ≤ rA) (hrJ_nn : 0 ≤ rJ)
    (hsl1 : 0 < (rA + rJ - 1 / 3) * (z0 : ℝ) - 2 / 3)
    (hsl2 : 0 < (rA + rJ) * (z0 : ℝ) - 2 / 3)
    (hB1 : (oh + rJ * (22315 / 100000)) / ((rA + rJ - 1 / 3) * (z0 : ℝ) - 2 / 3) ≤ B)
    (hB2 : min (30 / (z0 : ℝ)) ((10 + oh + rJ * (22315 / 100000)) / ((rA + rJ) * (z0 : ℝ) - 2 / 3)) ≤ B) :
    log (c : ℝ) ≤ B := by
  have hzR : (z0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz0
  have hK_ge : z0 + 1 ≤ K := by have := hr.hz_lt_K; omega
  have hrJ_le_inf : rJ ≤ score q (hex.weightLog false) 1 1 / 2 := by
    refine (hrJ.trans (optRate_mono hq (by omega) le_rfl)).trans ?_
    unfold optRate
    have hmono : score q (hex.weightLog false) 1 (1 - 2 / ((z0 + 1 : ℕ) : ℝ)) ≤
        score q (hex.weightLog false) 1 1 := by
      unfold score
      apply div_le_div_of_nonneg_right _ (by linarith : (0 : ℝ) ≤ q - 1)
      have hsq := Real.sqrt_le_sqrt (show (1 - 2 / ((z0 + 1 : ℕ) : ℝ)) * (2 * 1 - (1 - 2 / ((z0 + 1 : ℕ) : ℝ))) ≤ 1 * (2 * 1 - 1) by
        rw [show (1 - 2 / ((z0 + 1 : ℕ) : ℝ)) * (2 * 1 - (1 - 2 / ((z0 + 1 : ℕ) : ℝ))) = 1 - (2 / ((z0 + 1 : ℕ) : ℝ)) ^ 2 by ring]
        nlinarith [sq_nonneg (2 / ((z0 + 1 : ℕ) : ℝ))])
      have hc : 0 ≤ exp (-hex.weightLog false / 2) * sqrt q := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsq hc; linarith only [hmul]
    linarith [min_le_right (1 - 2 / ((z0 + 1 : ℕ) : ℝ)) (score q (hex.weightLog false) 1 (1 - 2 / ((z0 + 1 : ℕ) : ℝ)))]
  have hunif : ∀ m : ℕ, 1 ≤ m → rawLoss q false rJ m ≤ 2 / 3 := fun m hm =>
    (rawLoss_mono_rate hrJ_le_inf).trans (score_L_lt_half_bound hq hsc1 hrinf h4 hm)
  have hl1 := scaled_loss_le_of_uniform' hp hn hr hq (by omega) (hrJ.trans (optRate_mono hq (by omega) hK_ge)) (by norm_num) hunif
  have hl_tot : primeSum (lossAtOpt q false rJ (U ^ K * n ^ (K - z))) +
      primeSum (lossAtC (V2 ^ s)) ≤ (2 / 3) * log (c : ℝ) :=
    scaled_loss_sum_le_max hp hr hl1 le_rfl (by split_ifs <;> norm_num) (by norm_num) (lossC_V2_coeff hr.hV2_pos)
  have hz0R : (4 : ℝ) ≤ (z0 : ℝ) := by exact_mod_cast hz04
  have hoh_nn : 0 ≤ oh := by
    unfold overheadQ at hoh
    linarith [log_pos (by norm_num : (1 : ℝ) < 2), log_pos (by norm_num : (1 : ℝ) < 3),
      le_max_left (0 : ℝ) (log 3 + budget q)]
  have hpos_r : 0 < rA + rJ := by nlinarith only [hsl2, hz0R]
  have hpos_r' : 0 < rA + rJ - 1 / 3 := by nlinarith only [hsl1, hz0R]
  have hsl1' : 0 < (rA + rJ - 1 / 3) * (z : ℝ) - 2 / 3 := by nlinarith only [hsl1, hzR, hpos_r']
  have hsl2' : 0 < (rA + rJ) * (z : ℝ) - 2 / 3 := by nlinarith only [hsl2, hzR, hpos_r]
  exact scaled_hex_core hp hn hr false hq (by omega) hoh hrA_nn hrJ_nn
    (fun _ => hrA.trans (optRate_mono hq hz04 hz0)) (by simp)
    (fun _ => hl_tot) (by simp) hsl1' hsl2'
    (by simp only [Bool.false_eq_true, ↓reduceIte]
        exact (div_le_div_of_nonneg_left (by nlinarith only [hoh_nn, hrJ_nn]) hsl1
          (by nlinarith only [hzR, hpos_r'])).trans hB1)
    (by simp only [Bool.false_eq_true, ↓reduceIte]
        refine le_trans (min_le_min
          (div_le_div_of_nonneg_left (by norm_num) (by linarith) hzR)
          (div_le_div_of_nonneg_left (by nlinarith only [hoh_nn, hrJ_nn]) hsl2
            (by nlinarith only [hzR, hpos_r]))) hB2)

/-- Unconditional (modulo `openai/math`) elimination of ALL scaled `z ≥ 18` at `q = 16/5`. -/
theorem scaled_z_ge_18_elim {a b c n K z s U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n) (hz18 : 18 ≤ z)
    (hr : ScaledReduced a b c n K z s U V1 V2) : False := by
  have hlc := scaled_uniform_bound hp hn hr (q := 16/5) (rA := 32498/100000) (rJ := 13814/100000)
    (oh := 21936/10000) (B := 160/100) (z0 := 18)
    (by norm_num) (by norm_num) hz18
    (by simp only [score, weightLog]; beal_num)
    (by simp only [score, weightLog]; beal_num)
    (uniform_h4_of (by simp only [score, weightLog]; push_cast; beal_num) (by simp only [score, weightLog]; push_cast; beal_num))
    (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
    (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
    (by simp only [overheadQ, budget]; beal_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
  have ⟨_, _, hc5, _, _, _⟩ := pyth_bounds hp
  have hge : log (5 : ℝ) ≤ log (c : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hc5)
  have hlt : (160 : ℝ) / 100 < log (5 : ℝ) := by beal_num
  linarith

/-- Unconditional (modulo `openai/math`) elimination of scaled `z = 7, s = 1` via `Fiber.six(17/5)`. -/
theorem scaled_z7_s1_elim {a b c n K U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n)
    (hr : ScaledReduced a b c n K 7 1 U V1 V2) : False := by
  have hV1_eq : V1 = n ^ 6 := by simpa using hr.hV1_eq
  have hV_lt_c : V1 * V2 < c := by
    have ⟨_, _, _, _, hac, hbc⟩ := pyth_bounds hp
    rcases hr.uv_perm with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> assumption
  have hc_ge65 : 65 ≤ c := by
    have h64 : 64 ≤ n ^ 6 := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ n ^ 6 := Nat.pow_le_pow_left hn 6
    have h1 : V1 ≤ V1 * V2 := Nat.le_mul_of_pos_right V1 hr.hV2_pos
    omega
  have hps := scaled_primSum hp hn hr
  have hfT : Full 7 (c ^ 7) := Full.pow hp.2.2.1 7
  have hvalid : ValidQ Fiber.six (17 / 5) 7 (4576 / 10000) :=
    ValidQ.mk (by norm_num) (by simp [Fiber.minM]; norm_num) (by simp [Fiber.cap]; norm_num) (by simp [unitGainQ, Fiber.s, score, Shape.weightLog, Fiber.same]; beal_num)
  have hexp : expenseQ Fiber.six (17 / 5) 1 ≤ 2918 / 1000 := by
    simp [expenseQ, s, delta, e, d, k, Shape.n, budget, totalLoss]; beal_num
  have hU_pos : 0 < U := by rcases hr.uv_perm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hp.1; exact hp.2.1]
  have hc_posR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hp.2.2.1
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hV2_posR : (0 : ℝ) < (V2 : ℝ) := by exact_mod_cast hr.hV2_pos
  have hlogc_ge : log (65 : ℝ) ≤ log (c : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hc_ge65)
  have hlogc_gt : (4174 : ℝ) / 1000 ≤ log (c : ℝ) := hlogc_ge.trans' (by beal_num)
  have hA_big : (9 : ℝ) ≤ (7 / 3) * log (c : ℝ) + log (26 / 25 : ℝ) := by
    have : 0 ≤ log (26 / 25 : ℝ) := Real.log_nonneg (by norm_num)
    linarith
  have htop : log (((U ^ K * n ^ (K - 7) : ℕ) : ℝ) ^ (2 / Fiber.six.d) + ((V2 ^ 1 : ℕ) : ℝ) ^ (2 / Fiber.six.d)) ≤
      (7 / 3) * log (c : ℝ) + log (26 / 25 : ℝ) := by
    have hd6 : Fiber.six.d = 6 := by simp [d, k, s, Shape.n]; norm_num
    rw [hd6, show (2 : ℝ) / 6 = 1 / 3 by norm_num]; simp only [pow_one]
    have hV2_lt : V2 < c := lt_of_le_of_lt (Nat.le_mul_of_pos_left V2 (by have := hr.hV1_gt; omega)) hV_lt_c
    have h1 : ((U ^ K * n ^ (K - 7) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ ((c ^ 7 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show U ^ K * n ^ (K - 7) ≤ c ^ 7 by have := hr.heq; omega)) (by norm_num)
    have h2 : (V2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (c : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hV2_lt.le) (by norm_num)
    have hsum : ((U ^ K * n ^ (K - 7) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) + (V2 : ℝ) ^ ((1 : ℝ) / 3) ≤
        (26 / 25 : ℝ) * (c : ℝ) ^ ((7 : ℝ) / 3) := by
      have hcr : ((c ^ 7 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) = (c : ℝ) ^ ((7 : ℝ) / 3) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hvr : (c : ℝ) ^ ((1 : ℝ) / 3) ≤ (1 / 25 : ℝ) * (c : ℝ) ^ ((7 : ℝ) / 3) := by
        have hcsq : (25 : ℝ) ≤ (c : ℝ) ^ 2 := by
          have : (65 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_ge65
          nlinarith
        calc (c : ℝ) ^ ((1 : ℝ) / 3) = (1 / 25) * (25 * (c : ℝ) ^ ((1 : ℝ) / 3)) := by ring
          _ ≤ (1 / 25) * ((c : ℝ) ^ 2 * (c : ℝ) ^ ((1 : ℝ) / 3)) := by gcongr
          _ = (1 / 25) * (c : ℝ) ^ ((7 : ℝ) / 3) := by
            rw [← Real.rpow_natCast (c : ℝ) 2, ← Real.rpow_add (by positivity)]; norm_num
      linarith
    have hUn_posR : (0 : ℝ) < ((U ^ K * n ^ (K - 7) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (by exact_mod_cast mul_pos (pow_pos hU_pos K) (pow_pos (by omega : 0 < n) _)) _
    have hlog := Real.log_le_log (add_pos hUn_posR (Real.rpow_pos_of_pos hV2_posR _)) hsum
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hc_posR _).ne', Real.log_rpow hc_posR] at hlog
    linarith
  have hfib := fiberQ_on_PrimSum gH hps hfT hvalid hA_big htop
  -- Tax bounds: tax(U^K * n^(K-7)) ≤ (5/6) * log n, tax(V2) ≤ (5/6) * log V2
  have htaxU : primeSum (fiberTax Fiber.six (U ^ K * n ^ (K - 7))) ≤ (5 / 6) * log (n : ℝ) := by
    have hd6 : Fiber.six.d = 6 := by simp [d, k, s, Shape.n]; norm_num
    refine primeSum_le_mul_log (fiberTax_fin Fiber.six _) fun p => ?_
    unfold fiberTax; rw [hd6]
    by_cases hpn : p.val ∣ n
    · have hnp : (1 : ℝ) ≤ (n.factorization p.val : ℝ) := by
        exact_mod_cast p.property.factorization_pos_of_dvd (by omega) hpn
      have hm1 : 1 ≤ (U ^ K * n ^ (K - 7)).factorization p.val :=
        p.property.factorization_pos_of_dvd (by positivity)
          (dvd_mul_of_dvd_right (dvd_pow hpn (by have := hr.hz_lt_K; omega)) _)
      rw [if_neg (by omega)]
      have hmax : max (0 : ℝ) (1 - ((U ^ K * n ^ (K - 7)).factorization p.val : ℝ) / 6) ≤ 5 / 6 := by
        refine max_le (by norm_num) ?_
        have : (1 : ℝ) ≤ ((U ^ K * n ^ (K - 7)).factorization p.val : ℝ) := by exact_mod_cast hm1
        linarith
      nlinarith only [hmax, hnp]
    · by_cases hpU : p.val ∣ U
      · have hge : 6 ≤ (U ^ K * n ^ (K - 7)).factorization p.val := by
          rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
            Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
          have hfU := p.property.factorization_pos_of_dvd hU_pos.ne' hpU
          have := hr.hz_lt_K; nlinarith only [this, hfU]
        rw [if_neg (by omega), max_eq_left (by have hgeR : (6 : ℝ) ≤ ((U ^ K * n ^ (K - 7)).factorization p.val : ℝ) := (by exact_mod_cast hge); linarith)]
        positivity
      · have hnd : ¬ p.val ∣ U ^ K * n ^ (K - 7) := fun hd =>
          (p.property.dvd_mul.mp hd).elim (fun h1 => hpU (p.property.dvd_of_dvd_pow h1))
            (fun h2 => hpn (p.property.dvd_of_dvd_pow h2))
        simp [Nat.factorization_eq_zero_of_not_dvd hnd]
  have htaxV : primeSum (fiberTax Fiber.six (V2 ^ 1)) ≤ (5 / 6) * log (V2 : ℝ) := by
    have hd6 : Fiber.six.d = 6 := by simp [d, k, s, Shape.n]; norm_num
    simp only [pow_one]
    refine primeSum_le_mul_log (fiberTax_fin Fiber.six _) fun p => ?_
    unfold fiberTax; rw [hd6]
    by_cases hpV : p.val ∣ V2
    · have hp1 : 1 ≤ V2.factorization p.val := p.property.factorization_pos_of_dvd hr.hV2_pos.ne' hpV
      rw [if_neg (by omega)]
      have hmax : max (0 : ℝ) (1 - (V2.factorization p.val : ℝ) / 6) ≤ 5 / 6 := by
        refine max_le (by norm_num) ?_
        have : (1 : ℝ) ≤ (V2.factorization p.val : ℝ) := by exact_mod_cast hp1
        linarith
      nlinarith only [hmax, show (1 : ℝ) ≤ (V2.factorization p.val : ℝ) by exact_mod_cast hp1]
    · simp [Nat.factorization_eq_zero_of_not_dvd hpV]
  have hlogV2 : log (V2 : ℝ) ≤ log (c : ℝ) - 6 * log (n : ℝ) := by
    have h1 : ((n ^ 6 : ℕ) : ℝ) * (V2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (hV1_eq ▸ hV_lt_c.le)
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), log_pow_eq] at h2
    push_cast at h2
    linarith
  rw [log_pow_eq] at hfib
  push_cast at hfib
  have hlogn_lt : log (n : ℝ) < log (2 : ℝ) := by
    have h26 : log (26 / 25 : ℝ) ≤ 4 / 100 := by beal_num
    have hln2 : (6931 : ℝ) / 10000 ≤ log (2 : ℝ) := by beal_num
    nlinarith only [hfib, htaxU, htaxV, hlogV2, hexp, hlogc_gt, h26, hln2]
  have hlt : n < 2 := by
    have : (n : ℝ) < (2 : ℝ) := by rwa [Real.log_lt_log_iff (by positivity) (by norm_num)] at hlogn_lt
    exact_mod_cast this
  omega

/-! ## 6. Explicit finite `c` upper bounds for all `7 ≤ z ≤ 17` (`n ≥ 2`) -/

theorem scaled_z_7_to_17_bounds {a b c n K z s U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n) (hz7 : 7 ≤ z) (hz17 : z ≤ 17)
    (hr : ScaledReduced a b c n K z s U V1 V2) :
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
    (z = 7 ∧ 3 ≤ s → c ≤ 75) := by
  have hK_gt := hr.hz_lt_K
  have hK_le := hr.hK_le
  have hs1 := hr.hs_pos
  have hsz := hr.hs_lt_z
  -- Helper for individual `z, s, K` cases with explicit `rawLoss` cap
  have hcase_hex : ∀ (orient : Bool) (q rA rJ oh α B : ℝ) (C : ℕ),
      (1 : ℝ) < q → 4 ≤ z → overheadQ q ≤ oh → 0 ≤ rA → 0 ≤ rJ → 0 ≤ α →
      (¬ orient → rA ≤ optRate q true z ∧ rJ ≤ optRate q false K ∧
        (∀ k : ℕ, 1 ≤ k → rawLoss q false rJ ((K - z) * (s / Nat.gcd s (z - s)) * k) ≤
          α * ((k * ((z - s) / Nat.gcd s (z - s)) : ℕ) : ℝ))) →
      (orient → rA ≤ optRate q true K ∧ rJ ≤ optRate q false z ∧
        (∀ k : ℕ, 1 ≤ k → rawLoss q true rA ((K - z) * (s / Nat.gcd s (z - s)) * k) ≤
          α * ((k * ((z - s) / Nat.gcd s (z - s)) : ℕ) : ℝ))) →
      (if s = 1 then (2 : ℝ) / 3 else if s = 2 then 1 / 3 else 0) ≤ α →
      0 < (rA + rJ - 1 / 3) * (z : ℝ) - α →
      0 < (rA + rJ) * (z : ℝ) - α →
      (oh + (if orient then rA else rJ) * (22315 / 100000)) / ((rA + rJ - 1 / 3) * (z : ℝ) - α) ≤ B →
      min (30 / (z : ℝ)) ((10 + oh + (if orient then rA else rJ) * (22315 / 100000)) /
        ((rA + rJ) * (z : ℝ) - α)) ≤ B →
      B < log ((C + 1 : ℕ) : ℝ) → c ≤ C := by
    intro orient q rA rJ oh α B C hq hz4 hoh hrA0 hrJ0 hα0 h0 h1 ha2 hsl1 hsl2 hB1 hB2 hBC
    have hlc := scaled_hex_core hp hn hr orient hq hz4 hoh hrA0 hrJ0
      (fun ho => (h0 ho).1) (fun ho => (h1 ho).2.1)
      (fun ho => scaled_loss_sum_le_max hp hr
        (scaled_lossAtOpt_le hp hn hr hq (by omega) (h0 ho).2.1 hα0 (h0 ho).2.2)
        le_rfl ha2 hα0 (lossC_V2_coeff hr.hV2_pos))
      (fun ho => scaled_loss_sum_le_max hp hr
        (scaled_lossAtOpt_le hp hn hr hq (by omega) (h1 ho).1 hα0 (h1 ho).2.2)
        le_rfl ha2 hα0 (lossC_V2_coeff hr.hV2_pos))
      hsl1 hsl2
      hB1 hB2
    exact le_of_log_lt_log_succ hp.2.2.1 (lt_of_le_of_lt hlc hBC)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hz12
    have hlc := scaled_uniform_bound hp hn hr (q := 33/10) (rA := 31647/100000) (rJ := 13725/100000)
      (oh := 22086/10000) (B := 290/100) (z0 := 12)
      (by norm_num) (by norm_num) hz12
      (by simp only [score, weightLog]; beal_num)
      (by simp only [score, weightLog]; beal_num)
      (uniform_h4_of (by simp only [score, weightLog]; push_cast; beal_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (by simp only [overheadQ, budget]; beal_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
    exact le_of_log_lt_log_succ hp.2.2.1 (lt_of_le_of_lt hlc (by push_cast; beal_num : (290 : ℝ) / 100 < log ((19 : ℕ) : ℝ)))
  · intro hz11; subst hz11
    have hlc := scaled_uniform_bound hp hn hr (q := 33/10) (rA := 31443/100000) (rJ := 13604/100000)
      (oh := 22086/10000) (B := 362/100) (z0 := 11)
      (by norm_num) (by norm_num) le_rfl
      (by simp only [score, weightLog]; beal_num)
      (by simp only [score, weightLog]; beal_num)
      (uniform_h4_of (by simp only [score, weightLog]; push_cast; beal_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (by simp only [overheadQ, budget]; beal_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
    exact le_of_log_lt_log_succ hp.2.2.1 (lt_of_le_of_lt hlc (by push_cast; beal_num : (362 : ℝ) / 100 < log ((38 : ℕ) : ℝ)))
  · intro hz10; subst hz10
    have hlc := scaled_uniform_bound hp hn hr (q := 17/5) (rA := 30950/100000) (rJ := 13709/100000)
      (oh := 22245/10000) (B := 485/100) (z0 := 10)
      (by norm_num) (by norm_num) le_rfl
      (by simp only [score, weightLog]; beal_num)
      (by simp only [score, weightLog]; beal_num)
      (uniform_h4_of (by simp only [score, weightLog]; push_cast; beal_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (by simp only [overheadQ, budget]; beal_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
    exact le_of_log_lt_log_succ hp.2.2.1 (lt_of_le_of_lt hlc (by push_cast; beal_num : (485 : ℝ) / 100 < log ((128 : ℕ) : ℝ)))
  · intro hz9; subst hz9
    have hlc := scaled_uniform_bound hp hn hr (q := 17/5) (rA := 30594/100000) (rJ := 13510/100000)
      (oh := 22245/10000) (B := 7450/1000) (z0 := 9)
      (by norm_num) (by norm_num) le_rfl
      (by simp only [score, weightLog]; beal_num)
      (by simp only [score, weightLog]; beal_num)
      (uniform_h4_of (by simp only [score, weightLog]; push_cast; beal_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (by simp only [overheadQ, budget]; beal_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
    exact le_of_log_lt_log_succ hp.2.2.1 (lt_of_le_of_lt hlc (by push_cast; beal_num : (7450 : ℝ) / 1000 < log ((1720 : ℕ) : ℝ)))
  · rintro ⟨rfl, rfl, rfl⟩
    exact hcase_hex true (18/5) (30175/100000) (13329/100000) (225843/100000) (2/3) (1583/100) 7500000
      (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
      (by norm_num) (by norm_num) (by norm_num) (by simp)
      (fun _ => ⟨le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num),
        le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num),
        fun k hk => by
          simp only [Nat.reduceSub, show Nat.gcd 1 7 = 1 by decide]; norm_num
          by_cases h9 : 9 ≤ k
          · have hrk : (30175 : ℝ) / 100000 ≤ optRate (18/5) true k :=
              le_trans (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (optRate_mono (by norm_num) (by norm_num) h9)
            unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))]
            positivity
          · interval_cases k <;> first
            | (apply rawLoss_lt4_le (by omega) (by omega); push_cast; norm_num)
            | (apply rawLoss_ge4_le (by omega) (by positivity) (by push_cast; norm_num); simp only [score, weightLog]; push_cast; beal_num)⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff]) (by push_cast; beal_num)
  · rintro ⟨rfl, rfl, hK10⟩
    exact hcase_hex true (18/5) (30513/100000) (13329/100000) (225843/100000) (2/3) (13369/1000) 640000
      (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
      (by norm_num) (by norm_num) (by norm_num) (by simp)
      (fun _ => ⟨(le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num) : (30513 : ℝ)/100000 ≤ optRate (18/5) true 10).trans (optRate_mono (by norm_num) (by norm_num) hK10),
        le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num),
        fun k hk => by
          simp only [Nat.reduceSub, show Nat.gcd 1 7 = 1 by decide]; norm_num
          set m := (K - 8) * k
          have hm_ge : 2 * k ≤ m := Nat.mul_le_mul_right k (by omega)
          have hm2 : 2 ≤ m := by nlinarith only [hk, hm_ge]
          have hkr : (k : ℝ) * 7 ≥ 7 * (k : ℝ) := by linarith
          by_cases h10 : 10 ≤ m
          · have hrk : (30513 : ℝ) / 100000 ≤ optRate (18/5) true m :=
              le_trans (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (optRate_mono (by norm_num) (by norm_num) h10)
            unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))]
            positivity
          · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
            refine le_trans (b := (1 : ℝ)) ?_ (by nlinarith only [hkR])
            interval_cases m <;> first
              | (apply rawLoss_lt4_le (by omega) (by omega); push_cast; norm_num)
              | (apply rawLoss_ge4_le (by omega) (by positivity) (by push_cast; norm_num); simp only [score, weightLog]; push_cast; beal_num)⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff]) (by push_cast; beal_num)
  · rintro ⟨rfl, rfl, rfl⟩
    exact hcase_hex false (17/5) (30094/100000) (13240/100000) (222436/100000) (63241/100000) (1345/100) 700000
      (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
      (by norm_num) (by norm_num) (by norm_num)
      (fun _ => ⟨le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num),
        le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num),
        fun k hk => by
          simp only [Nat.reduceSub, show Nat.gcd 4 4 = 4 by decide]; norm_num
          by_cases h9 : 9 ≤ k
          · have hrk : (13240 : ℝ) / 100000 ≤ optRate (17/5) false k :=
              le_trans (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (optRate_mono (by norm_num) (by norm_num) h9)
            unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))]
            positivity
          · interval_cases k <;> first
            | (apply rawLoss_lt4_le (by omega) (by omega); push_cast; norm_num)
            | (apply rawLoss_ge4_le (by omega) (by positivity) (by push_cast; norm_num); simp only [score, weightLog]; push_cast; beal_num)⟩)
      (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff]) (by push_cast; beal_num)
  · rintro ⟨rfl, rfl, hK10⟩
    exact hcase_hex false 3 (30889/100000) (12195/100000) (216715/100000) (36586/100000) (531/100) 205
      (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
      (by norm_num) (by norm_num) (by norm_num)
      (fun _ => ⟨le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num),
        (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num) : (12195 : ℝ)/100000 ≤ optRate 3 false 10).trans (optRate_mono (by norm_num) (by norm_num) hK10),
        fun k hk => by
          simp only [Nat.reduceSub, show Nat.gcd 4 4 = 4 by decide]; norm_num
          set m := (K - 8) * k
          have hKz : 2 ≤ K - 8 := by omega
          have hm2 : 2 ≤ m := Nat.le_trans (by norm_num) (Nat.mul_le_mul hKz hk)
          by_cases h10 : 10 ≤ m
          · have hrk : (12195 : ℝ) / 100000 ≤ optRate 3 false m :=
              le_trans (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (optRate_mono (by norm_num) (by norm_num) h10)
            unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))]
            positivity
          · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
            refine le_trans (b := (36586 / 100000 : ℝ)) ?_ (by nlinarith only [hkR])
            interval_cases m <;> first
              | (apply rawLoss_lt4_le (by omega) (by omega); push_cast; norm_num)
              | (apply rawLoss_ge4_le (by omega) (by positivity) (by push_cast; norm_num); simp only [score, weightLog]; push_cast; beal_num)⟩)
      (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff]) (by push_cast; beal_num)
  · rintro ⟨rfl, hs1', hs4'⟩
    have hs_cases : s = 2 ∨ s = 3 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
    rcases hs_cases with rfl | rfl | rfl | rfl | rfl
    · exact hcase_hex true (17/5) (30594/100000) (12859/100000) (222436/100000) (1/3) (485/100) 245
        (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
        (by norm_num) (by norm_num) (by norm_num) (by simp)
        (fun _ => ⟨(le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num) : (30594:ℝ)/100000 ≤ optRate (17/5) true 9).trans (optRate_mono (by norm_num) (by norm_num) hK_gt),
          le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num),
          fun k hk => by
            simp only [Nat.reduceSub, show Nat.gcd 2 6 = 2 by decide]; norm_num
            set m := (K - 8) * k
            have hKz : 1 ≤ K - 8 := by omega
            have hm1 : 1 ≤ m := Nat.le_trans (by norm_num) (Nat.mul_le_mul hKz hk)
            by_cases h9 : 9 ≤ m
            · have hrk : (30594 : ℝ) / 100000 ≤ optRate (17/5) true m :=
                le_trans (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (optRate_mono (by norm_num) (by norm_num) h9)
              unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))]; positivity
            · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
              refine le_trans (b := (1 : ℝ)) ?_ (by nlinarith only [hkR])
              interval_cases m <;> first
                | (apply rawLoss_lt4_le (by omega) (by omega); push_cast; norm_num)
                | (apply rawLoss_ge4_le (by omega) (by positivity) (by push_cast; norm_num); simp only [score, weightLog]; push_cast; beal_num)⟩)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff]) (by push_cast; beal_num)
    · exact hcase_hex false (17/5) (30094/100000) (13240/100000) (222436/100000) (8000/100000) (500/100) 245
        (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
        (by norm_num) (by norm_num) (by norm_num)
        (fun _ => ⟨le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num),
          le_optRate_of_le (by norm_num) (by norm_num) hK_gt (m0 := 9) (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num),
          fun k hk => by
            simp only [Nat.reduceSub, show Nat.gcd 3 5 = 1 by decide]; norm_num
            set m := (K - 8) * 3 * k
            have hKz : 1 ≤ K - 8 := by omega
            have hm3 : 3 ≤ m := Nat.le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul_right 3 hKz) hk)
            by_cases h9 : 9 ≤ m
            · have hrk : (13240 : ℝ) / 100000 ≤ optRate (17/5) false m :=
                le_optRate_of_le (by norm_num) (by norm_num) h9 (m0 := 9) (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
              unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))]; positivity
            · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
              refine le_trans (b := (40000 / 100000 : ℝ)) ?_ (by nlinarith only [hkR])
              interval_cases m <;> first
                | (apply rawLoss_lt4_le (by omega) (by omega); push_cast; norm_num)
                | (apply rawLoss_ge4_le (by omega) (by positivity) (by push_cast; norm_num); simp only [score, weightLog]; push_cast; beal_num)⟩)
        (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff]) (by push_cast; beal_num)
    · exact hcase_hex false (17/5) (30094/100000) (13240/100000) (222436/100000) (6000/100000) (500/100) 245
        (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
        (by norm_num) (by norm_num) (by norm_num)
        (fun _ => ⟨le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num),
          le_optRate_of_le (by norm_num) (by norm_num) hK_gt (m0 := 9) (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num),
          fun k hk => by
            simp only [Nat.reduceSub, show Nat.gcd 5 3 = 1 by decide]; norm_num
            set m := (K - 8) * 5 * k
            have hKz : 1 ≤ K - 8 := by omega
            have hm5 : 5 ≤ m := Nat.le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul_right 5 hKz) hk)
            by_cases h9 : 9 ≤ m
            · have hrk : (13240 : ℝ) / 100000 ≤ optRate (17/5) false m :=
                le_optRate_of_le (by norm_num) (by norm_num) h9 (m0 := 9) (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
              unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))]; positivity
            · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
              refine le_trans (b := (18000 / 100000 : ℝ)) ?_ (by nlinarith only [hkR])
              interval_cases m <;> first
                | (apply rawLoss_lt4_le (by omega) (by omega); push_cast; norm_num)
                | (apply rawLoss_ge4_le (by omega) (by positivity) (by push_cast; norm_num); simp only [score, weightLog]; push_cast; beal_num)⟩)
        (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff]) (by push_cast; beal_num)
    · exact hcase_hex false (16/5) (30493/100000) (12655/100000) (219349/100000) (37966/100000) (549/100) 245
        (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
        (by norm_num) (by norm_num) (by norm_num)
        (fun _ => ⟨le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num),
          (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num) : (12655:ℝ)/100000 ≤ optRate (16/5) false 9).trans (optRate_mono (by norm_num) (by norm_num) hK_gt),
          fun k hk => by
            simp only [Nat.reduceSub, show Nat.gcd 6 2 = 2 by decide]; norm_num
            set m := (K - 8) * 3 * k
            have hKz : 1 ≤ K - 8 := by omega
            have hm3 : 3 ≤ m := Nat.le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul_right 3 hKz) hk)
            by_cases h9 : 9 ≤ m
            · have hrk : (12655 : ℝ) / 100000 ≤ optRate (16/5) false m :=
                le_trans (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (optRate_mono (by norm_num) (by norm_num) h9)
              unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))]; positivity
            · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
              refine le_trans (b := (37966 / 100000 : ℝ)) ?_ (by nlinarith only [hkR])
              interval_cases m <;> first
                | (apply rawLoss_lt4_le (by omega) (by omega); push_cast; norm_num)
                | (apply rawLoss_ge4_le (by omega) (by positivity) (by push_cast; norm_num); simp only [score, weightLog]; push_cast; beal_num)⟩)
        (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff]) (by push_cast; beal_num)
    · exact hcase_hex false (17/5) (30094/100000) (13240/100000) (222436/100000) (7000/100000) (500/100) 245
        (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
        (by norm_num) (by norm_num) (by norm_num)
        (fun _ => ⟨le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num),
          le_optRate_of_le (by norm_num) (by norm_num) hK_gt (m0 := 9) (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num),
          fun k hk => by
            simp only [Nat.reduceSub, show Nat.gcd 7 1 = 1 by decide]; norm_num
            set m := (K - 8) * 7 * k
            have hKz : 1 ≤ K - 8 := by omega
            have hm7 : 7 ≤ m := Nat.le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul_right 7 hKz) hk)
            by_cases h9 : 9 ≤ m
            · have hrk : (13240 : ℝ) / 100000 ≤ optRate (17/5) false m :=
                le_optRate_of_le (by norm_num) (by norm_num) h9 (m0 := 9) (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)
              unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))]; positivity
            · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
              refine le_trans (b := (7000 / 100000 : ℝ)) ?_ (by nlinarith only [hkR])
              interval_cases m <;> first
                | (apply rawLoss_lt4_le (by omega) (by omega); push_cast; norm_num)
                | (apply rawLoss_ge4_le (by omega) (by positivity) (by push_cast; norm_num); simp only [score, weightLog]; push_cast; beal_num)⟩)
        (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff]) (by push_cast; beal_num)
  · rintro ⟨rfl, rfl⟩
    exact hcase_hex true (18/5) (29700/100000) (12798/100000) (225843/100000) (1/3) (755/100) 1900
      (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
      (by norm_num) (by norm_num) (by norm_num) (by simp)
      (fun _ => ⟨(le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num) : (29700:ℝ)/100000 ≤ optRate (18/5) true 8).trans (optRate_mono (by norm_num) (by norm_num) hK_gt),
        le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num),
        fun k hk => by
          simp only [Nat.reduceSub, show Nat.gcd 2 5 = 1 by decide]; norm_num
          set m := (K - 7) * 2 * k
          have hKz : 1 ≤ K - 7 := by omega
          have hm2 : 2 ≤ m := Nat.le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul_right 2 hKz) hk)
          by_cases h8 : 8 ≤ m
          · have hrk : (29700 : ℝ) / 100000 ≤ optRate (18/5) true m :=
              le_trans (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (optRate_mono (by norm_num) (by norm_num) h8)
            unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))]; positivity
          · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
            refine le_trans (b := (1 : ℝ)) ?_ (by nlinarith only [hkR])
            interval_cases m <;> first
              | (apply rawLoss_lt4_le (by omega) (by omega); push_cast; norm_num)
              | (apply rawLoss_ge4_le (by omega) (by positivity) (by push_cast; norm_num); simp only [score, weightLog]; push_cast; beal_num)⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff]) (by push_cast; beal_num)
  · rintro ⟨rfl, hs3⟩
    have hs_cases : s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by omega
    rcases hs_cases with rfl | rfl | rfl | rfl
    · exact hcase_hex false (17/5) (29358/100000) (12859/100000) (222436/100000) (9646/100000) (430/100) 75
        (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
        (by norm_num) (by norm_num) (by norm_num)
        (fun _ => ⟨le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num),
          (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num) : (12859:ℝ)/100000 ≤ optRate (17/5) false 8).trans (optRate_mono (by norm_num) (by norm_num) hK_gt),
          fun k hk => by
            simp only [Nat.reduceSub, show Nat.gcd 3 4 = 1 by decide]; norm_num
            set m := (K - 7) * 3 * k
            have hKz : 1 ≤ K - 7 := by omega
            have hm3 : 3 ≤ m := Nat.le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul_right 3 hKz) hk)
            by_cases h8 : 8 ≤ m
            · have hrk : (12859 : ℝ) / 100000 ≤ optRate (17/5) false m :=
                le_trans (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (optRate_mono (by norm_num) (by norm_num) h8)
              unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))]; positivity
            · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
              refine le_trans (b := (4 * (9646 / 100000) : ℝ)) ?_ (by nlinarith only [hkR])
              interval_cases m <;> first
                | (apply rawLoss_lt4_le (by omega) (by omega); push_cast; norm_num)
                | (apply rawLoss_ge4_le (by omega) (by positivity) (by push_cast; norm_num); simp only [score, weightLog]; push_cast; beal_num)⟩)
        (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff]) (by push_cast; beal_num)
    · exact hcase_hex false (18/5) (29000/100000) (13330/100000) (225843/100000) (7300/100000) (428/100) 75
        (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
        (by norm_num) (by norm_num) (by norm_num)
        (fun _ => ⟨le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num),
          (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num) : (13330:ℝ)/100000 ≤ optRate (18/5) false 8).trans (optRate_mono (by norm_num) (by norm_num) hK_gt),
          fun k hk => by
            simp only [Nat.reduceSub, show Nat.gcd 4 3 = 1 by decide]; norm_num
            set m := (K - 7) * 4 * k
            have hKz : 1 ≤ K - 7 := by omega
            have hm4 : 4 ≤ m := Nat.le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul_right 4 hKz) hk)
            by_cases h8 : 8 ≤ m
            · have hrk : (13330 : ℝ) / 100000 ≤ optRate (18/5) false m :=
                le_trans (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (optRate_mono (by norm_num) (by norm_num) h8)
              unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))]; positivity
            · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
              refine le_trans (b := (3 * (7300 / 100000) : ℝ)) ?_ (by nlinarith only [hkR])
              interval_cases m <;> first
                | (apply rawLoss_lt4_le (by omega) (by omega); push_cast; norm_num)
                | (apply rawLoss_ge4_le (by omega) (by positivity) (by push_cast; norm_num); simp only [score, weightLog]; push_cast; beal_num)⟩)
        (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff]) (by push_cast; beal_num)
    · exact hcase_hex false (18/5) (29000/100000) (13330/100000) (225843/100000) (7000/100000) (428/100) 75
        (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
        (by norm_num) (by norm_num) (by norm_num)
        (fun _ => ⟨le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num),
          (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num) : (13330:ℝ)/100000 ≤ optRate (18/5) false 8).trans (optRate_mono (by norm_num) (by norm_num) hK_gt),
          fun k hk => by
            simp only [Nat.reduceSub, show Nat.gcd 5 2 = 1 by decide]; norm_num
            set m := (K - 7) * 5 * k
            have hKz : 1 ≤ K - 7 := by omega
            have hm5 : 5 ≤ m := Nat.le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul_right 5 hKz) hk)
            by_cases h8 : 8 ≤ m
            · have hrk : (13330 : ℝ) / 100000 ≤ optRate (18/5) false m :=
                le_trans (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (optRate_mono (by norm_num) (by norm_num) h8)
              unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))]; positivity
            · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
              refine le_trans (b := (2 * (7000 / 100000) : ℝ)) ?_ (by nlinarith only [hkR])
              interval_cases m <;> first
                | (apply rawLoss_lt4_le (by omega) (by omega); push_cast; norm_num)
                | (apply rawLoss_ge4_le (by omega) (by positivity) (by push_cast; norm_num); simp only [score, weightLog]; push_cast; beal_num)⟩)
        (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff]) (by push_cast; beal_num)
    · exact hcase_hex false (18/5) (29000/100000) (13330/100000) (225843/100000) (8200/100000) (428/100) 75
        (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
        (by norm_num) (by norm_num) (by norm_num)
        (fun _ => ⟨le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num),
          (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num) : (13330:ℝ)/100000 ≤ optRate (18/5) false 8).trans (optRate_mono (by norm_num) (by norm_num) hK_gt),
          fun k hk => by
            simp only [Nat.reduceSub, show Nat.gcd 6 1 = 1 by decide]; norm_num
            set m := (K - 7) * 6 * k
            have hKz : 1 ≤ K - 7 := by omega
            have hm6 : 6 ≤ m := Nat.le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul_right 6 hKz) hk)
            by_cases h8 : 8 ≤ m
            · have hrk : (13330 : ℝ) / 100000 ≤ optRate (18/5) false m :=
                le_trans (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (optRate_mono (by norm_num) (by norm_num) h8)
              unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))]; positivity
            · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
              refine le_trans (b := (8200 / 100000 : ℝ)) ?_ (by nlinarith only [hkR])
              interval_cases m <;> first
                | (apply rawLoss_lt4_le (by omega) (by omega); push_cast; norm_num)
                | (apply rawLoss_ge4_le (by omega) (by positivity) (by push_cast; norm_num); simp only [score, weightLog]; push_cast; beal_num)⟩)
        (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff]) (by push_cast; beal_num)

/-! ## 7. Explicit finite `c` / `n` bounds for all 8 `hexFib8` signatures -/

theorem scaled_hexFib8_bounds {a b c n K z s U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n)
    (hr : ScaledReduced a b c n K z s U V1 V2)
    (hmem : (K, z, s) ∈ Reduction.hexFib8) :
    ((K, z, s) = (6, 5, 4) → c ≤ 1150) ∧
    ((K, z, s) = (7, 5, 3) → c ≤ 3750) ∧
    ((K, z, s) = (7, 5, 4) → c ≤ 1700) ∧
    ((K, z, s) = (7, 6, 2) → c ≤ 700000000 ∧ n ≤ 161) ∧
    ((K, z, s) = (7, 6, 4) → c ≤ 200000) ∧
    ((K, z, s) = (7, 6, 5) → c ≤ 930) ∧
    ((K, z, s) = (8, 6, 5) → c ≤ 145) ∧
    ((K, z, s) = (10, 6, 4) → c ≤ 145) := by
  have ⟨_, _, hc5, _, hac, hbc⟩ := pyth_bounds hp
  have hU_pos : 0 < U := by rcases hr.uv_perm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hp.1; exact hp.2.1]
  have hV_lt_c : V1 * V2 < c := by rcases hr.uv_perm with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> assumption
  have hV2_lt_c : V2 < c := lt_of_le_of_lt (Nat.le_mul_of_pos_left V2 (by have := hr.hV1_gt; omega)) hV_lt_c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (6, 5, 4): Fiber.four at q = 5/2, M = 5 ≥ 4, ZERO TAX!
    intro h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hn_eq : n = V1 ^ 4 := by simpa using hr.hV1_eq.symm
    have hps : PrimitiveSum (c ^ 5) (U ^ 6 * n) (V2 ^ 4) := by simpa using scaled_primSum hp hn hr
    have hheq : U ^ 6 * n + V2 ^ 4 = c ^ 5 := by simpa using hr.heq
    have hfT : Full 5 (c ^ 5) := Full.pow hp.2.2.1 5
    have hvalid : ValidQ Fiber.four (5 / 2) 5 (5679 / 10000) :=
      ValidQ.mk (by norm_num) (by simp [Fiber.minM]; norm_num) (by simp [Fiber.cap]; norm_num) (by simp [unitGainQ, Fiber.s, score, Shape.weightLog, Fiber.same]; beal_num)
    have hexp : expenseQ Fiber.four (5 / 2) 1 ≤ 20186 / 10000 := by
      simp [expenseQ, s, delta, e, d, k, Shape.n, budget, totalLoss]; beal_num
    have hd4 : Fiber.four.d = 4 := by simp [d, k, s, Shape.n]; norm_num
    have htaxU : primeSum (fiberTax Fiber.four (U ^ 6 * n)) = 0 := by
      have hz : ∀ p : Nat.Primes, fiberTax Fiber.four (U ^ 6 * n) p = 0 := fun p => by
        unfold fiberTax; rw [hd4]
        by_cases hd : p.val ∣ U ^ 6 * n
        · have hge : 4 ≤ (U ^ 6 * n).factorization p.val := by
            rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
              Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hn_eq,
              Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            rcases p.property.dvd_mul.mp hd with h1 | h2
            · have := p.property.factorization_pos_of_dvd hU_pos.ne' (p.property.dvd_of_dvd_pow h1); omega
            · have := p.property.factorization_pos_of_dvd (by have := hr.hV1_gt; omega) (p.property.dvd_of_dvd_pow (hn_eq ▸ h2)); omega
          rw [if_neg (by omega), max_eq_left (by have hgeR : (4 : ℝ) ≤ ((U ^ 6 * n).factorization p.val : ℝ) := (by exact_mod_cast hge); linarith)]
        · simp [Nat.factorization_eq_zero_of_not_dvd hd]
      unfold primeSum; simp [hz]
    have htaxV : primeSum (fiberTax Fiber.four (V2 ^ 4)) = 0 := by
      have hz : ∀ p : Nat.Primes, fiberTax Fiber.four (V2 ^ 4) p = 0 := fun p => by
        unfold fiberTax; rw [hd4]
        by_cases hd : p.val ∣ V2 ^ 4
        · have hge : 4 ≤ (V2 ^ 4).factorization p.val := by
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            have := p.property.factorization_pos_of_dvd hr.hV2_pos.ne' (p.property.dvd_of_dvd_pow hd); omega
          rw [if_neg (by omega), max_eq_left (by have hgeR : (4 : ℝ) ≤ ((V2 ^ 4).factorization p.val : ℝ) := (by exact_mod_cast hge); linarith)]
        · rw [Nat.factorization_eq_zero_of_not_dvd hd]; simp
      unfold primeSum; simp [hz]
    have hc_posR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hp.2.2.1
    by_cases hsmall : log (c : ℝ) < 18 / 5
    · exact le_of_log_lt_log_succ hp.2.2.1 (lt_trans hsmall (by push_cast; beal_num : (18 : ℝ) / 5 < log ((1151 : ℕ) : ℝ)))
    · push Not at hsmall
      have htop' : log (((U ^ 6 * n : ℕ) : ℝ) ^ (2 / Fiber.four.d) + ((V2 ^ 4 : ℕ) : ℝ) ^ (2 / Fiber.four.d)) ≤
          (5 / 2) * log (c : ℝ) + log (29 / 20 : ℝ) := by
        rw [hd4, show (2 : ℝ) / 4 = 1 / 2 by norm_num]
        have h1 : ((U ^ 6 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ (c : ℝ) ^ ((5 : ℝ) / 2) := by
          have h1' : ((U ^ 6 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ ((c ^ 5 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show U ^ 6 * n ≤ c ^ 5 by omega)) (by norm_num)
          rwa [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hc_posR.le, show ((5 : ℕ) : ℝ) * (1 / 2) = 5 / 2 by norm_num] at h1'
        have hV2_bd : ((V2 ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ (9 / 20 : ℝ) * (c : ℝ) ^ ((5 : ℝ) / 2) := by
          have : (400 : ℝ) / 81 * ((V2 ^ 4 : ℕ) : ℝ) ≤ ((c ^ 5 : ℕ) : ℝ) := by
            have h5 : 5 * V2 ^ 4 ≤ c ^ 5 := by
              calc 5 * V2 ^ 4 ≤ c * c ^ 4 := Nat.mul_le_mul hc5 (Nat.pow_le_pow_left hV2_lt_c.le 4)
                _ = c ^ 5 := by ring
            have h5r : (5 : ℝ) * ((V2 ^ 4 : ℕ) : ℝ) ≤ ((c ^ 5 : ℕ) : ℝ) := by exact_mod_cast h5
            linarith [show (0 : ℝ) ≤ ((V2 ^ 4 : ℕ) : ℝ) by positivity]
          have hc5r : ((c ^ 5 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = (c : ℝ) ^ ((5 : ℝ) / 2) := by
            rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hc_posR.le]; norm_num
          have hr' := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [Real.mul_rpow (by norm_num) (by positivity),
            show ((400 : ℝ) / 81) ^ ((1 : ℝ) / 2) = 20 / 9 by
              rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
                show (400 : ℝ) = 20 ^ 2 by norm_num, show (81 : ℝ) = 9 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)],
            hc5r] at hr'
          linarith
        have hUn_posR : (0 : ℝ) < ((U ^ 6 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_pos_of_pos (by exact_mod_cast mul_pos (pow_pos hU_pos 6) (by omega : 0 < n)) _
        have hV2p_posR : (0 : ℝ) < ((V2 ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_pos_of_pos (by exact_mod_cast pow_pos hr.hV2_pos 4) _
        have hlog := Real.log_le_log (add_pos hUn_posR hV2p_posR)
          (show ((U ^ 6 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 2) + ((V2 ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ (29 / 20 : ℝ) * (c : ℝ) ^ ((5 : ℝ) / 2) by linarith)
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hc_posR _).ne', Real.log_rpow hc_posR] at hlog
        linarith
      have hA_big : (9 : ℝ) ≤ (5 / 2) * log (c : ℝ) + log (29 / 20 : ℝ) := by
        have : 0 ≤ log (29 / 20 : ℝ) := Real.log_nonneg (by norm_num)
        linarith
      have hfib := fiberQ_on_PrimSum gH hps hfT hvalid hA_big htop'
      rw [log_pow_eq, htaxU, htaxV, sub_zero, sub_zero] at hfib
      push_cast at hfib
      have hfib' : (28395 : ℝ) / 10000 * log (c : ℝ) ≤
          (5 / 2) * log (c : ℝ) + log (29 / 20 : ℝ) + expenseQ Fiber.four (5 / 2) 1 := by
        rwa [← mul_assoc, show (5679 : ℝ) / 10000 * 5 = 28395 / 10000 by norm_num] at hfib
      have hlc_lt : log (c : ℝ) < 7048 / 1000 := by
        have h29 : log (29 / 20 : ℝ) ≤ 3716 / 10000 := by beal_num
        linarith only [hfib', hexp, h29]
      have hlogc_lt : log (c : ℝ) < log ((1151 : ℕ) : ℝ) :=
        lt_of_lt_of_le hlc_lt (by push_cast; beal_num)
      exact le_of_log_lt_log_succ hp.2.2.1 hlogc_lt
  · -- (7, 5, 3)
    intro h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hlc := scaled_hex_core hp hn hr true (q := 19/5) (rA := 28645/100000) (rJ := 11055/100000)
      (oh := 229472/100000) (α := 3120/100000) (B := 822/100)
      (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
      (by norm_num) (by norm_num) (by simp) (fun _ => le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (by simp)
      (fun _ => scaled_loss_sum_le_max hp hr
        (scaled_lossAtOpt_le hp hn hr (by norm_num) (by norm_num)
          (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (by norm_num) fun k hk => by
          simp only [Nat.reduceSub, show Nat.gcd 3 2 = 1 by decide]; norm_num
          by_cases h7 : 7 ≤ 6 * k
          · have hrk : (28645 : ℝ) / 100000 ≤ optRate (19/5) true (6 * k) :=
              le_trans (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (optRate_mono (by norm_num) (by norm_num) h7)
            unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))]; positivity
          · have hk1 : k = 1 := by omega
            subst hk1; simp only [mul_one]
            apply rawLoss_ge4_le (by omega) (by positivity) (by push_cast; norm_num)
            simp only [score, weightLog]; push_cast; beal_num)
        le_rfl (by norm_num) (by norm_num) (lossC_V2_coeff hr.hV2_pos))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
    exact le_of_log_lt_log_succ hp.2.2.1 (lt_of_le_of_lt hlc (by push_cast; beal_num : (822 : ℝ) / 100 < log ((3751 : ℕ) : ℝ)))
  · -- (7, 5, 4)
    intro h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hlc := scaled_hex_core hp hn hr true (q := 19/5) (rA := 28645/100000) (rJ := 11055/100000)
      (oh := 229472/100000) (α := 0) (B := 742/100)
      (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
      (by norm_num) (by norm_num) (by simp) (fun _ => le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (by simp)
      (fun _ => scaled_loss_sum_le_max hp hr
        (scaled_lossAtOpt_le hp hn hr (by norm_num) (by norm_num)
          (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) le_rfl fun k hk => by
          simp only [Nat.reduceSub, show Nat.gcd 4 1 = 1 by decide]; norm_num
          have h7 : 7 ≤ 8 * k := by omega
          have hrk : (28645 : ℝ) / 100000 ≤ optRate (19/5) true (8 * k) :=
            le_trans (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (optRate_mono (by norm_num) (by norm_num) h7)
          unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))])
        le_rfl (by norm_num) le_rfl (lossC_V2_coeff hr.hV2_pos))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
    exact le_of_log_lt_log_succ hp.2.2.1 (lt_of_le_of_lt hlc (by push_cast; beal_num : (742 : ℝ) / 100 < log ((1701 : ℕ) : ℝ)))
  · -- (7, 6, 2): c ≤ 700,000,000 from Global.hex(19/5), and n ≤ 161 from Fiber.six(33/10)!
    intro h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    constructor
    · have hlc := scaled_hex_core hp hn hr false (q := 19/5) (rA := 27604/100000) (rJ := 13188/100000)
        (oh := 229472/100000) (α := 1/3) (B := 2036/100)
        (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
        (by norm_num) (by norm_num) (fun _ => le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (by simp)
        (fun _ => scaled_loss_sum_le_max hp hr
          (scaled_lossAtOpt_le hp hn hr (by norm_num) (by norm_num)
            (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (by norm_num) fun k hk => by
            simp only [Nat.reduceSub, show Nat.gcd 2 4 = 2 by decide]; norm_num
            by_cases h7 : 7 ≤ k
            · have hrk : (13188 : ℝ) / 100000 ≤ optRate (19/5) false k :=
                le_trans (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (optRate_mono (by norm_num) (by norm_num) h7)
              unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))]; positivity
            · interval_cases k <;> first
            | (apply rawLoss_lt4_le (by omega) (by omega); push_cast; norm_num)
            | (apply rawLoss_ge4_le (by omega) (by positivity) (by push_cast; norm_num); simp only [score, weightLog]; push_cast; beal_num))
          le_rfl (by norm_num) (by norm_num) (lossC_V2_coeff hr.hV2_pos))
        (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
      exact le_of_log_lt_log_succ hp.2.2.1 (lt_of_le_of_lt hlc (by push_cast; beal_num : (2036 : ℝ) / 100 < log ((700000001 : ℕ) : ℝ)))
    · -- Fiber.six at q = 33/10, M = 6, D = 5/6
      have hc_posR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hp.2.2.1
      have hn_pos : 0 < n := by omega
      have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have hV2_posR : (0 : ℝ) < (V2 : ℝ) := by exact_mod_cast hr.hV2_pos
      have hV1_eq : V1 = n ^ 2 := by
        have h1 : V1 ^ 2 = (n ^ 2) ^ 2 := calc
          V1 ^ 2 = n ^ 4 := hr.hV1_eq
          _ = (n ^ 2) ^ 2 := by ring
        exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp h1
      have hlogc_ge : 2 * log (n : ℝ) ≤ log (c : ℝ) := by
        have h1 : ((n ^ 2 : ℕ) : ℝ) ≤ (c : ℝ) := by
          exact_mod_cast (show n ^ 2 ≤ c by rw [← hV1_eq]; exact (Nat.le_mul_of_pos_right V1 hr.hV2_pos).trans hV_lt_c.le)
        have h2 := Real.log_le_log (by exact_mod_cast pow_pos hn_pos 2) h1
        rw [log_pow_eq] at h2; push_cast at h2; exact h2
      by_cases hsmall : 2 * log (c : ℝ) + log (9 / 8 : ℝ) < 9
      · have hlogn_lt : log (n : ℝ) < log (162 : ℝ) := by
          have : 0 ≤ log (9 / 8 : ℝ) := Real.log_nonneg (by norm_num)
          have : (5 : ℝ) ≤ log (162 : ℝ) := by beal_num
          linarith
        have : n < 162 := by
          have : (n : ℝ) < (162 : ℝ) := by rwa [Real.log_lt_log_iff hn_posR (by norm_num)] at hlogn_lt
          exact_mod_cast this
        omega
      · push Not at hsmall
        have hps : PrimitiveSum (c ^ 6) (U ^ 7 * n) (V2 ^ 2) := by simpa using scaled_primSum hp hn hr
        have hheq : U ^ 7 * n + V2 ^ 2 = c ^ 6 := by simpa using hr.heq
        have hfT : Full 6 (c ^ 6) := Full.pow hp.2.2.1 6
        have hvalid : ValidQ Fiber.six (33 / 10) 6 (4525 / 10000) :=
          ValidQ.mk (by norm_num) (by simp [Fiber.minM]; norm_num) (by simp [Fiber.cap]; norm_num) (by simp [unitGainQ, Fiber.s, score, Shape.weightLog, Fiber.same]; beal_num)
        have hexp : expenseQ Fiber.six (33 / 10) 1 ≤ 2912 / 1000 := by
          simp [expenseQ, s, delta, e, d, k, Shape.n, budget, totalLoss]; beal_num
        have hd6 : Fiber.six.d = 6 := by simp [d, k, s, Shape.n]; norm_num
        have htop : log (((U ^ 7 * n : ℕ) : ℝ) ^ (2 / Fiber.six.d) + ((V2 ^ 2 : ℕ) : ℝ) ^ (2 / Fiber.six.d)) ≤
            2 * log (c : ℝ) + log (9 / 8 : ℝ) := by
          rw [hd6, show (2 : ℝ) / 6 = 1 / 3 by norm_num]
          have h1 : ((U ^ 7 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ (c : ℝ) ^ (2 : ℝ) := by
            have h1' : ((U ^ 7 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ ((c ^ 6 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show U ^ 7 * n ≤ c ^ 6 by omega)) (by norm_num)
            rwa [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hc_posR.le, show ((6 : ℕ) : ℝ) * (1 / 3) = 2 by norm_num] at h1'
          have h2 : ((V2 ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ (1 / 8 : ℝ) * (c : ℝ) ^ (2 : ℝ) := by
            have h512 : 512 * V2 ^ 2 ≤ c ^ 6 := by
              calc 512 * V2 ^ 2 ≤ 625 * V2 ^ 2 := by omega
                _ = 5 ^ 4 * V2 ^ 2 := by norm_num
                _ ≤ c ^ 4 * c ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hc5 4) (Nat.pow_le_pow_left hV2_lt_c.le 2)
                _ = c ^ 6 := by ring
            have hc6r : ((c ^ 6 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) = (c : ℝ) ^ (2 : ℝ) := by
              rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hc_posR.le]; norm_num
            have hr' := Real.rpow_le_rpow (by positivity) (by exact_mod_cast h512 : (512 : ℝ) * ((V2 ^ 2 : ℕ) : ℝ) ≤ ((c ^ 6 : ℕ) : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 3)
            rw [Real.mul_rpow (by norm_num) (by positivity),
              show (512 : ℝ) ^ ((1 : ℝ) / 3) = 8 by
                rw [show (512 : ℝ) = (8 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; norm_num,
              hc6r] at hr'
            linarith
          have hUn_posR : (0 : ℝ) < ((U ^ 7 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
            Real.rpow_pos_of_pos (by exact_mod_cast mul_pos (pow_pos hU_pos 7) hn_pos) _
          have hV2p_posR : (0 : ℝ) < ((V2 ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
            Real.rpow_pos_of_pos (by exact_mod_cast pow_pos hr.hV2_pos 2) _
          have hlog := Real.log_le_log (add_pos hUn_posR hV2p_posR)
            (show ((U ^ 7 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) + ((V2 ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ (9 / 8 : ℝ) * (c : ℝ) ^ (2 : ℝ) by linarith)
          rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hc_posR _).ne', Real.log_rpow hc_posR] at hlog
          linarith
        have hfib := fiberQ_on_PrimSum gH hps hfT hvalid hsmall htop
        have htaxU : primeSum (fiberTax Fiber.six (U ^ 7 * n)) ≤ (5 / 6) * log (n : ℝ) := by
          refine primeSum_le_mul_log (fiberTax_fin Fiber.six _) fun p => ?_
          unfold fiberTax; rw [hd6]
          by_cases hpn : p.val ∣ n
          · have hnp : (1 : ℝ) ≤ (n.factorization p.val : ℝ) := by exact_mod_cast p.property.factorization_pos_of_dvd (by omega) hpn
            have hm1 : 1 ≤ (U ^ 7 * n).factorization p.val := p.property.factorization_pos_of_dvd (by positivity) (dvd_mul_of_dvd_right hpn _)
            rw [if_neg (by omega)]
            have hmax : max (0 : ℝ) (1 - ((U ^ 7 * n).factorization p.val : ℝ) / 6) ≤ 5 / 6 :=
              max_le (by norm_num) (by have hm1R : (1 : ℝ) ≤ ((U ^ 7 * n).factorization p.val : ℝ) := (by exact_mod_cast hm1); linarith)
            nlinarith only [hmax, hnp]
          · by_cases hpU : p.val ∣ U
            · have hge : 6 ≤ (U ^ 7 * n).factorization p.val := by
                rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
                  Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
                have := p.property.factorization_pos_of_dvd hU_pos.ne' hpU; omega
              rw [if_neg (by omega), max_eq_left (by have hgeR : (6 : ℝ) ≤ ((U ^ 7 * n).factorization p.val : ℝ) := (by exact_mod_cast hge); linarith)]; positivity
            · have hnd : ¬ p.val ∣ U ^ 7 * n := fun hd =>
                (p.property.dvd_mul.mp hd).elim (fun h1 => hpU (p.property.dvd_of_dvd_pow h1)) hpn
              simp [Nat.factorization_eq_zero_of_not_dvd hnd]
        have htaxV : primeSum (fiberTax Fiber.six (V2 ^ 2)) ≤ (2 / 3) * log (V2 : ℝ) := by
          refine primeSum_le_mul_log (fiberTax_fin Fiber.six _) fun p => ?_
          unfold fiberTax; rw [hd6]
          by_cases hpV : p.val ∣ V2
          · have hp1 : 1 ≤ V2.factorization p.val := p.property.factorization_pos_of_dvd hr.hV2_pos.ne' hpV
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, if_neg (by omega)]
            have hmax : max (0 : ℝ) (1 - ((2 * V2.factorization p.val : ℕ) : ℝ) / 6) ≤ 2 / 3 :=
              max_le (by norm_num) (by have : (1 : ℝ) ≤ (V2.factorization p.val : ℝ) := (by exact_mod_cast hp1); push_cast; linarith)
            nlinarith only [hmax, show (1 : ℝ) ≤ (V2.factorization p.val : ℝ) by exact_mod_cast hp1]
          · have hnd : ¬ p.val ∣ V2 ^ 2 := fun hd => hpV (p.property.dvd_of_dvd_pow hd)
            rw [Nat.factorization_eq_zero_of_not_dvd hnd]; simp
        have hlogV2 : log (V2 : ℝ) ≤ log (c : ℝ) - 2 * log (n : ℝ) := by
          have h1 : ((n ^ 2 : ℕ) : ℝ) * (V2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (hV1_eq ▸ hV_lt_c.le)
          have hn2_posR : (0 : ℝ) < ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos hn_pos 2
          have h2 := Real.log_le_log (mul_pos hn2_posR hV2_posR) h1
          rw [Real.log_mul hn2_posR.ne' hV2_posR.ne', log_pow_eq] at h2
          push_cast at h2
          linarith
        rw [log_pow_eq] at hfib
        push_cast at hfib
        have hfib' : (2715 : ℝ) / 1000 * log (c : ℝ) -
            primeSum (fiberTax Fiber.six (U ^ 7 * n)) - primeSum (fiberTax Fiber.six (V2 ^ 2)) ≤
            2 * log (c : ℝ) + log (9 / 8 : ℝ) + expenseQ Fiber.six (33 / 10) 1 := by
          rwa [← mul_assoc, show (4525 : ℝ) / 10000 * 6 = 2715 / 1000 by norm_num] at hfib
        have hln_lt : log (n : ℝ) < 5087 / 1000 := by
          have h98 : log (9 / 8 : ℝ) ≤ 118 / 1000 := by beal_num
          linarith only [hfib', htaxU, htaxV, hlogV2, hlogc_ge, hexp, h98]
        have hlogn_lt : log (n : ℝ) < log (162 : ℝ) :=
          lt_of_lt_of_le hln_lt (by beal_num)
        have : n < 162 := by
          have : (n : ℝ) < (162 : ℝ) := by rwa [Real.log_lt_log_iff hn_posR (by norm_num)] at hlogn_lt
          exact_mod_cast this
        omega
  · -- (7, 6, 4)
    intro h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hlc := scaled_hex_core hp hn hr false (q := 17/5) (rA := 28209/100000) (rJ := 12300/100000)
      (oh := 222436/100000) (α := 24601/100000) (B := 12205/1000)
      (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
      (by norm_num) (by norm_num) (fun _ => le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (by simp)
      (fun _ => scaled_loss_sum_le_max hp hr
        (scaled_lossAtOpt_le hp hn hr (by norm_num) (by norm_num)
          (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (by norm_num) fun k hk => by
          simp only [Nat.reduceSub, show Nat.gcd 4 2 = 2 by decide]; norm_num
          by_cases h7 : 7 ≤ 2 * k
          · have hrk : (12300 : ℝ) / 100000 ≤ optRate (17/5) false (2 * k) :=
              le_trans (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (optRate_mono (by norm_num) (by norm_num) h7)
            unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))]; positivity
          · have hk3 : k ≤ 3 := by omega
            interval_cases k <;> first
            | (apply rawLoss_lt4_le (by omega) (by omega); push_cast; norm_num)
            | (apply rawLoss_ge4_le (by omega) (by positivity) (by push_cast; norm_num); simp only [score, weightLog]; push_cast; beal_num))
        le_rfl (by norm_num) (by norm_num) (lossC_V2_coeff hr.hV2_pos))
      (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
    exact le_of_log_lt_log_succ hp.2.2.1 (lt_of_le_of_lt hlc (by push_cast; beal_num : (12205 : ℝ) / 1000 < log ((200001 : ℕ) : ℝ)))
  · -- (7, 6, 5)
    intro h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hlc := scaled_hex_core hp hn hr false (q := 19/5) (rA := 27604/100000) (rJ := 13188/100000)
      (oh := 229472/100000) (α := 10658/100000) (B := 683/100)
      (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
      (by norm_num) (by norm_num) (fun _ => le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (by simp)
      (fun _ => scaled_loss_sum_le_max hp hr
        (scaled_lossAtOpt_le hp hn hr (by norm_num) (by norm_num)
          (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (by norm_num) fun k hk => by
          simp only [Nat.reduceSub, show Nat.gcd 5 1 = 1 by decide]; norm_num
          by_cases h7 : 7 ≤ 5 * k
          · have hrk : (13188 : ℝ) / 100000 ≤ optRate (19/5) false (5 * k) :=
              le_trans (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (optRate_mono (by norm_num) (by norm_num) h7)
            unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))]; positivity
          · have hk1 : k = 1 := by omega
            subst hk1; simp only [mul_one]
            apply rawLoss_ge4_le (by omega) (by positivity) (by push_cast; norm_num)
            simp only [score, weightLog]; push_cast; beal_num)
        le_rfl (by norm_num) (by norm_num) (lossC_V2_coeff hr.hV2_pos))
      (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
    exact le_of_log_lt_log_succ hp.2.2.1 (lt_of_le_of_lt hlc (by push_cast; beal_num : (683 : ℝ) / 100 < log ((931 : ℕ) : ℝ)))
  · -- (8, 6, 5)
    intro h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hlc := scaled_hex_core hp hn hr true (q := 18/5) (rA := 29700/100000) (rJ := 11969/100000)
      (oh := 225843/100000) (α := 0) (B := 495/100)
      (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
      (by norm_num) (by norm_num) (by simp) (fun _ => le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (by simp)
      (fun _ => scaled_loss_sum_le_max hp hr
        (scaled_lossAtOpt_le hp hn hr (by norm_num) (by norm_num)
          (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) le_rfl fun k hk => by
          simp only [Nat.reduceSub, show Nat.gcd 5 1 = 1 by decide]; norm_num
          have h8 : 8 ≤ 10 * k := by omega
          have hrk : (29700 : ℝ) / 100000 ≤ optRate (18/5) true (10 * k) :=
            le_trans (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (optRate_mono (by norm_num) (by norm_num) h8)
          unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))])
        le_rfl (by norm_num) le_rfl (lossC_V2_coeff hr.hV2_pos))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
    exact le_of_log_lt_log_succ hp.2.2.1 (lt_of_le_of_lt hlc (by push_cast; beal_num : (495 : ℝ) / 100 < log ((146 : ℕ) : ℝ)))
  · -- (10, 6, 4)
    intro h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hlc := scaled_hex_core hp hn hr true (q := 18/5) (rA := 30513/100000) (rJ := 11969/100000)
      (oh := 225843/100000) (α := 6497/100000) (B := 497/100)
      (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
      (by norm_num) (by norm_num) (by simp) (fun _ => le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num))
      (by simp)
      (fun _ => scaled_loss_sum_le_max hp hr
        (scaled_lossAtOpt_le hp hn hr (by norm_num) (by norm_num)
          (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (by norm_num) fun k hk => by
          simp only [Nat.reduceSub, show Nat.gcd 4 2 = 2 by decide]; norm_num
          by_cases h10 : 10 ≤ 8 * k
          · have hrk : (30513 : ℝ) / 100000 ≤ optRate (18/5) true (8 * k) :=
              le_trans (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (optRate_mono (by norm_num) (by norm_num) h10)
            unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))]; positivity
          · have hk1 : k = 1 := by omega
            subst hk1; simp only [mul_one]
            apply rawLoss_ge4_le (by omega) (by positivity) (by push_cast; norm_num)
            simp only [score, weightLog]; push_cast; beal_num)
        le_rfl (by norm_num) (by norm_num) (lossC_V2_coeff hr.hV2_pos))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
    exact le_of_log_lt_log_succ hp.2.2.1 (lt_of_le_of_lt hlc (by push_cast; beal_num : (497 : ℝ) / 100 < log ((146 : ℕ) : ℝ)))

/-! ## 8. Clamps for `(7, 6, 1)` and `(7, 6, 3)` (ready for Package 2 Runge certs) -/

/-- For `(7, 6, 1)`, given `log (U * n) ≤ 269/10`, `Fiber.six(17/5)` yields `n ≤ 7` and `log c ≤ 31.43`. -/
theorem scaled_761_fiber_clamp {a b c n U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n)
    (hr : ScaledReduced a b c n 7 6 1 U V1 V2)
    (hX : log ((U * n : ℕ) : ℝ) ≤ 269 / 10) :
    n ≤ 7 ∧ log (c : ℝ) ≤ 3143 / 100 := by
  have ⟨_, _, hc5, _, hac, hbc⟩ := pyth_bounds hp
  have hU_pos : 0 < U := by rcases hr.uv_perm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hp.1; exact hp.2.1]
  have hV_lt_c : V1 * V2 < c := by rcases hr.uv_perm with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> assumption
  have hV2_lt_c : V2 < c := lt_of_le_of_lt (Nat.le_mul_of_pos_left V2 (by have := hr.hV1_gt; omega)) hV_lt_c
  have hc_posR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hp.2.2.1
  have hn_pos : 0 < n := by omega
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hV2_posR : (0 : ℝ) < (V2 : ℝ) := by exact_mod_cast hr.hV2_pos
  have hV1_eq : V1 = n ^ 5 := by simpa using hr.hV1_eq
  have hheq : U ^ 7 * n + V2 = c ^ 6 := by simpa using hr.heq
  have hlogc_cap : log (c : ℝ) ≤ 3143 / 100 := by
    have h45 : (4 : ℝ) / 5 * ((c ^ 6 : ℕ) : ℝ) ≤ ((U ^ 7 * n : ℕ) : ℝ) := by
      have h5 : 5 * V2 ≤ c ^ 6 := by
        calc 5 * V2 ≤ c * c ^ 5 := Nat.mul_le_mul hc5 (hV2_lt_c.le.trans (Nat.le_self_pow (by norm_num) c))
          _ = c ^ 6 := by ring
      have h1 : (5 : ℝ) * (V2 : ℝ) ≤ ((c ^ 6 : ℕ) : ℝ) := by exact_mod_cast h5
      have h2 : ((U ^ 7 * n : ℕ) : ℝ) + (V2 : ℝ) = ((c ^ 6 : ℕ) : ℝ) := by exact_mod_cast hheq
      linarith
    have hle : ((U ^ 7 * n : ℕ) : ℝ) ≤ ((U * n : ℕ) : ℝ) ^ 7 := by
      exact_mod_cast (show U ^ 7 * n ≤ (U * n) ^ 7 by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) n))
    have hc6_posR : (0 : ℝ) < ((c ^ 6 : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.2.2.1 6
    have hUn_posR : (0 : ℝ) < ((U * n : ℕ) : ℝ) := by exact_mod_cast mul_pos hU_pos hn_pos
    have hlog := Real.log_le_log (mul_pos (by norm_num) hc6_posR) (h45.trans hle)
    rw [Real.log_mul (by norm_num) hc6_posR.ne', log_pow_eq, Real.log_pow] at hlog
    push_cast at hlog
    rw [Nat.cast_mul] at hX
    have h54 : -log (4 / 5 : ℝ) = log (5 / 4 : ℝ) := by rw [← Real.log_inv]; norm_num
    linarith [prim_log_5_4]
  refine ⟨?_, hlogc_cap⟩
  by_cases hsmall : 2 * log (c : ℝ) + log (15 / 14 : ℝ) < 9
  · have hlogn : 5 * log (n : ℝ) ≤ log (c : ℝ) := by
      have h1 : ((n ^ 5 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast (hV1_eq ▸ (Nat.le_mul_of_pos_right V1 hr.hV2_pos).trans hV_lt_c.le)
      have h2 := Real.log_le_log (by exact_mod_cast pow_pos hn_pos 5) h1
      rw [log_pow_eq] at h2; push_cast at h2; exact h2
    have : 0 ≤ log (15 / 14 : ℝ) := Real.log_nonneg (by norm_num)
    have : log (n : ℝ) < log (8 : ℝ) := by have h8 : (2 : ℝ) ≤ log (8 : ℝ) := (by beal_num); linarith
    have : n < 8 := by
      have : (n : ℝ) < 8 := by rwa [Real.log_lt_log_iff hn_posR (by norm_num)] at this
      exact_mod_cast this
    omega
  · push Not at hsmall
    have hps : PrimitiveSum (c ^ 6) (U ^ 7 * n) (V2 ^ 1) := by simpa using scaled_primSum hp hn hr
    have hfT : Full 6 (c ^ 6) := Full.pow hp.2.2.1 6
    have hvalid : ValidQ Fiber.six (17 / 5) 6 (4527 / 10000) :=
      ValidQ.mk (by norm_num) (by simp [Fiber.minM]; norm_num) (by simp [Fiber.cap]; norm_num) (by simp [unitGainQ, Fiber.s, score, Shape.weightLog, Fiber.same]; beal_num)
    have hexp : expenseQ Fiber.six (17 / 5) 1 ≤ 2918 / 1000 := by
      simp [expenseQ, s, delta, e, d, k, Shape.n, budget, totalLoss]; beal_num
    have hd6 : Fiber.six.d = 6 := by simp [d, k, s, Shape.n]; norm_num
    have htop : log (((U ^ 7 * n : ℕ) : ℝ) ^ (2 / Fiber.six.d) + ((V2 ^ 1 : ℕ) : ℝ) ^ (2 / Fiber.six.d)) ≤
        2 * log (c : ℝ) + log (15 / 14 : ℝ) := by
      rw [hd6, show (2 : ℝ) / 6 = 1 / 3 by norm_num]
      have h1 : ((U ^ 7 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ (c : ℝ) ^ (2 : ℝ) := by
        have h1' : ((U ^ 7 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ ((c ^ 6 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show U ^ 7 * n ≤ c ^ 6 by omega)) (by norm_num)
        rwa [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hc_posR.le, show ((6 : ℕ) : ℝ) * (1 / 3) = 2 by norm_num] at h1'
      have h2 : ((V2 ^ 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ (1 / 14 : ℝ) * (c : ℝ) ^ (2 : ℝ) := by
        have h2744 : 2744 * V2 ≤ c ^ 6 := by
          calc 2744 * V2 ≤ 3125 * V2 := by omega
            _ = 5 ^ 5 * V2 := by norm_num
            _ ≤ c ^ 5 * c := Nat.mul_le_mul (Nat.pow_le_pow_left hc5 5) hV2_lt_c.le
            _ = c ^ 6 := by ring
        have hc6r : ((c ^ 6 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) = (c : ℝ) ^ (2 : ℝ) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hc_posR.le]; norm_num
        have hr' := Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2744 : (2744 : ℝ) * (V2 : ℝ) ≤ ((c ^ 6 : ℕ) : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [Real.mul_rpow (by norm_num) hV2_posR.le,
          show (2744 : ℝ) ^ ((1 : ℝ) / 3) = 14 by
            rw [show (2744 : ℝ) = (14 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; norm_num,
          hc6r] at hr'
        simp only [pow_one]; linarith
      have hUn_posR : (0 : ℝ) < ((U ^ 7 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_pos_of_pos (by exact_mod_cast mul_pos (pow_pos hU_pos 7) hn_pos) _
      have hV2p_posR : (0 : ℝ) < ((V2 ^ 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_pos_of_pos (by exact_mod_cast pow_pos hr.hV2_pos 1) _
      have hlog := Real.log_le_log (add_pos hUn_posR hV2p_posR)
        (show ((U ^ 7 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) + ((V2 ^ 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ (15 / 14 : ℝ) * (c : ℝ) ^ (2 : ℝ) by linarith)
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hc_posR _).ne', Real.log_rpow hc_posR] at hlog
      linarith
    have hfib := fiberQ_on_PrimSum gH hps hfT hvalid hsmall htop
    have htaxU : primeSum (fiberTax Fiber.six (U ^ 7 * n)) ≤ (5 / 6) * log (n : ℝ) := by
      refine primeSum_le_mul_log (fiberTax_fin Fiber.six _) fun p => ?_
      unfold fiberTax; rw [hd6]
      by_cases hpn : p.val ∣ n
      · have hnp : (1 : ℝ) ≤ (n.factorization p.val : ℝ) := by exact_mod_cast p.property.factorization_pos_of_dvd (by omega) hpn
        have hm1 : 1 ≤ (U ^ 7 * n).factorization p.val := p.property.factorization_pos_of_dvd (by positivity) (dvd_mul_of_dvd_right hpn _)
        rw [if_neg (by omega)]
        have hmax : max (0 : ℝ) (1 - ((U ^ 7 * n).factorization p.val : ℝ) / 6) ≤ 5 / 6 :=
          max_le (by norm_num) (by have hm1R : (1 : ℝ) ≤ ((U ^ 7 * n).factorization p.val : ℝ) := (by exact_mod_cast hm1); linarith)
        nlinarith only [hmax, hnp]
      · by_cases hpU : p.val ∣ U
        · have hge : 6 ≤ (U ^ 7 * n).factorization p.val := by
            rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
              Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            have := p.property.factorization_pos_of_dvd hU_pos.ne' hpU; omega
          rw [if_neg (by omega), max_eq_left (by have hgeR : (6 : ℝ) ≤ ((U ^ 7 * n).factorization p.val : ℝ) := (by exact_mod_cast hge); linarith)]; positivity
        · have hnd : ¬ p.val ∣ U ^ 7 * n := fun hd =>
            (p.property.dvd_mul.mp hd).elim (fun h1 => hpU (p.property.dvd_of_dvd_pow h1)) hpn
          simp [Nat.factorization_eq_zero_of_not_dvd hnd]
    have htaxV : primeSum (fiberTax Fiber.six (V2 ^ 1)) ≤ (5 / 6) * log (V2 : ℝ) := by
      simp only [pow_one]
      refine primeSum_le_mul_log (fiberTax_fin Fiber.six _) fun p => ?_
      unfold fiberTax; rw [hd6]
      by_cases hpV : p.val ∣ V2
      · have hp1 : 1 ≤ V2.factorization p.val := p.property.factorization_pos_of_dvd hr.hV2_pos.ne' hpV
        rw [if_neg (by omega)]
        have hmax : max (0 : ℝ) (1 - (V2.factorization p.val : ℝ) / 6) ≤ 5 / 6 :=
          max_le (by norm_num) (by have hp1R : (1 : ℝ) ≤ (V2.factorization p.val : ℝ) := (by exact_mod_cast hp1); linarith)
        nlinarith only [hmax, show (1 : ℝ) ≤ (V2.factorization p.val : ℝ) by exact_mod_cast hp1]
      · simp [Nat.factorization_eq_zero_of_not_dvd hpV]
    have hlogV2 : log (V2 : ℝ) ≤ log (c : ℝ) - 5 * log (n : ℝ) := by
      have h1 : ((n ^ 5 : ℕ) : ℝ) * (V2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (hV1_eq ▸ hV_lt_c.le)
      have hn5_posR : (0 : ℝ) < ((n ^ 5 : ℕ) : ℝ) := by exact_mod_cast pow_pos hn_pos 5
      have h2 := Real.log_le_log (mul_pos hn5_posR hV2_posR) h1
      rw [Real.log_mul hn5_posR.ne' hV2_posR.ne', log_pow_eq] at h2
      push_cast at h2
      linarith
    rw [log_pow_eq] at hfib
    push_cast at hfib
    have hfib' : (27162 : ℝ) / 10000 * log (c : ℝ) -
        primeSum (fiberTax Fiber.six (U ^ 7 * n)) - primeSum (fiberTax Fiber.six (V2 ^ 1)) ≤
        2 * log (c : ℝ) + log (15 / 14 : ℝ) + expenseQ Fiber.six (17 / 5) 1 := by
      rwa [← mul_assoc, show (4527 : ℝ) / 10000 * 6 = 27162 / 10000 by norm_num] at hfib
    have hln_lt : log (n : ℝ) < 2079 / 1000 := by
      have h15 : log (15 / 14 : ℝ) ≤ 7 / 100 := by beal_num
      linarith only [hfib', htaxU, htaxV, hlogV2, hexp, hlogc_cap, h15]
    have hlogn_lt : log (n : ℝ) < log (8 : ℝ) :=
      lt_of_lt_of_le hln_lt (by beal_num)
    have : n < 8 := by
      have : (n : ℝ) < 8 := by rwa [Real.log_lt_log_iff hn_posR (by norm_num)] at hlogn_lt
      exact_mod_cast this
    omega

/-- For `(7, 6, 3)`, in the low-`λ` regime `V1^2 ≤ c`, `Global.hex(19/5)` gives `c ≤ 47,000,000`. -/
theorem scaled_763_low_lam_bound {a b c n U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n)
    (hr : ScaledReduced a b c n 7 6 3 U V1 V2)
    (hlam : V1 ^ 2 ≤ c) :
    c ≤ 47000000 := by
  have hlogV1 : log (V1 : ℝ) ≤ (1 / 2) * log (c : ℝ) := by
    have hV1_pos : 0 < V1 := by have := hr.hV1_gt; omega
    have h1 := Real.log_le_log (by exact_mod_cast pow_pos hV1_pos 2) (by exact_mod_cast hlam : ((V1 ^ 2 : ℕ) : ℝ) ≤ (c : ℝ))
    rw [log_pow_eq] at h1; push_cast at h1; linarith
  have hlc := scaled_hex_core hp hn hr false (q := 19/5) (rA := 27604/100000) (rJ := 13188/100000)
    (oh := 229472/100000) (α := 31594/100000) (B := 17665/1000)
    (by norm_num) (by norm_num) (by simp only [overheadQ, budget]; beal_num)
    (by norm_num) (by norm_num) (fun _ => le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (by simp)
    (fun _ => by
      have h1 := scaled_lossAtOpt_le hp hn hr (q := 19/5) (side := false) (r_val := 13188/100000) (by norm_num) (by norm_num)
        (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (by norm_num : (0 : ℝ) ≤ 63188/100000) fun k hk => by
        simp only [Nat.reduceSub, show Nat.gcd 3 3 = 3 by decide]; norm_num
        by_cases h7 : 7 ≤ k
        · have hrk : (13188 : ℝ) / 100000 ≤ optRate (19/5) false k :=
            le_trans (le_optRate_of (by push_cast; norm_num) (by simp only [score, weightLog]; push_cast; beal_num)) (optRate_mono (by norm_num) (by norm_num) h7)
          unfold rawLoss; rw [if_neg (by omega), if_pos (by omega), max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))]; positivity
        · interval_cases k <;> first
            | (apply rawLoss_lt4_le (by omega) (by omega); push_cast; norm_num)
            | (apply rawLoss_ge4_le (by omega) (by positivity) (by push_cast; norm_num); simp only [score, weightLog]; push_cast; beal_num)
      have hC0 : primeSum (lossAtC (V2 ^ 3)) = 0 := primeSum_lossAtC_pow_ge_three le_rfl
      rw [hC0, add_zero]
      linarith only [h1, hlogV1])
    (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_le_iff])
  exact le_of_log_lt_log_succ hp.2.2.1 (lt_of_le_of_lt hlc (by push_cast; beal_num : (17665 : ℝ) / 1000 < log ((47000001 : ℕ) : ℝ)))

end Jesmanowicz.HexFiberAnalytic
