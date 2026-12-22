/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GaussianAGRS.RadialMonotonicity

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact `d`-Dimensional Geometric Contraction Rate `γ_d` and Limit `C_*(d, λ)` (Theorem 2(1))

Proves:
1. Initial centered radius `R₁² = (d / λ) ln(1 + λ) < d`.
2. Exact centered radial recursion (Equation 2.1) and strict `d / (d + 2)` contraction
   `R_{k+1}² < (d / (d + 2)) R_k²` via strict Jensen + 1D Chebyshev centering.
3. Exponential upper bound `w_{j+1} < M_d (ln(1 + λ)/λ)^{d/2} e^{-γ_d j} < M_d e^{-γ_d j}`.
4. Existence and positivity of the asymptotic constant `C_*(d, λ) = lim_{k→∞} e^{γ_d k} w_k > 0`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set Filter

namespace GaussianAGRS

/-! ### Elementary Exponential Inequalities -/

lemma exp_neg_ge_one_sub (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

lemma exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hg0 : g 0 = 0 := by simp [g]
  have hg' : ∀ t ≥ 0, 0 ≤ deriv g t := by
    intro t ht
    have hd : HasDerivAt g (t - 1 + Real.exp (-t)) t := by
      have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub (hasDerivAt_id t).neg.exp
      have hfun : (((fun _ : ℝ => (1 : ℝ)) - id + fun u => u ^ 2 / 2) -
          fun u => Real.exp ((-id) u)) = g := by ext u; simp [g]
      have hval : (0 : ℝ) - 1 + ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 - Real.exp ((-id) t) * -1 =
          t - 1 + Real.exp (-t) := by norm_num; ring
      rw [hfun, hval] at h
      exact h
    rw [hd.deriv]
    linarith [Real.add_one_le_exp (-t)]
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hg_diff : Differentiable ℝ g := by unfold g; fun_prop
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont.continuousOn
      hg_diff.differentiableOn fun t ht => hg' t (interior_subset ht)
  have hge : g 0 ≤ g x := hmono le_rfl hx hx
  dsimp only [g] at hge hg0
  linarith

lemma log_one_sub_ge_neg_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -2 * x ≤ Real.log (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have hexp : Real.exp (-2 * x) ≤ 1 - x := by
    have h1 := exp_neg_le_quadratic (by linarith : 0 ≤ 2 * x)
    rw [show (-2 : ℝ) * x = -(2 * x) by ring]
    nlinarith
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

lemma gammaRate_pos {d : ℕ} (hd : 1 ≤ d) : 0 < gammaRate d := by
  unfold gammaRate
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hfrac : (0 : ℝ) < 2 / (d : ℝ) := by positivity
  have hlog : 0 < Real.log (1 + 2 / (d : ℝ)) := Real.log_pos (by linarith)
  positivity

lemma ballConst_pos {d : ℕ} (hd : 1 ≤ d) : 0 < ballConst d := by
  unfold ballConst
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

lemma exp_neg_gammaRate_eq {d : ℕ} (hd : 1 ≤ d) :
    Real.exp (-gammaRate d) = ((d : ℝ) / ((d : ℝ) + 2)) ^ ((d : ℝ) / 2) := by
  unfold gammaRate
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have h1 : 1 + 2 / (d : ℝ) = ((d : ℝ) + 2) / (d : ℝ) := by field_simp [hd_pos.ne']
  rw [h1, show -((d : ℝ) / 2 * Real.log (((d : ℝ) + 2) / (d : ℝ))) =
      Real.log (((d : ℝ) / ((d : ℝ) + 2))) * ((d : ℝ) / 2) by
    rw [Real.log_div (by positivity) hd_pos.ne', Real.log_div hd_pos.ne' (by positivity)]; ring,
    ← Real.rpow_def_of_pos (by positivity)]

/-! ### Centered Reference Sequence Formulas and Exact Recursion (Eq. 2.1) -/

lemma refLevel_zero (d : ℕ) (σ ρ : ℝ) : refLevel d σ ρ 0 = 0 := rfl

lemma refMass_zero (d : ℕ) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) : refMass d σ ρ 0 = 1 := by
  unfold refMass refLevel
  rw [superlevelSet_zero d hσ hρ 0, measure_univ, ENNReal.toReal_one]

lemma refLevel_one (d : ℕ) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) : refLevel d σ ρ 1 = 1 := by
  change 0 + survivalAt d σ ρ 0 0 / (proposalMeasure d σ ρ (superlevelSet d σ ρ 0 0)).toReal = 1
  unfold survivalAt
  rw [superlevelSet_zero d hσ hρ 0, measure_univ, measure_univ, ENNReal.toReal_one]
  norm_num

lemma refNormRadius_eq_superlevelRadius (d : ℕ) (σ ρ : ℝ) (k : ℕ) :
    refNormRadius d σ ρ k = superlevelRadius d σ ρ 0 (refLevel d σ ρ k) := rfl

lemma refNormRadius_pos {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    {k : ℕ} (hk : 1 ≤ k) : 0 < refNormRadius d σ ρ k := by
  cases k with
  | zero => omega
  | succ m =>
    have hm := refSeq_strict_mono hd hσ hρ m
    have hpos : 0 < refLevel d σ ρ (m + 1) := lt_of_le_of_lt hm.1 hm.2.1
    exact superlevelRadius_pos hσ hρ 0 hpos hm.2.2.1

lemma refSuperlevel_eq_closedBallE {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    {k : ℕ} (hk : 1 ≤ k) :
    superlevelSet d σ ρ 0 (refLevel d σ ρ k) =
      closedBallE 0 (proposalStd σ ρ * refNormRadius d σ ρ k) := by
  cases k with
  | zero => omega
  | succ m =>
    have hm := refSeq_strict_mono hd hσ hρ m
    have hpos : 0 < refLevel d σ ρ (m + 1) := lt_of_le_of_lt hm.1 hm.2.1
    rw [superlevelSet_eq_closedBallE hσ hρ 0 hpos hm.2.2.1.le]
    have hmc : modeCenter σ ρ (0 : Fin d → ℝ) = 0 := by ext i; simp [modeCenter]
    rw [hmc]; rfl

lemma refNormRadius_one_sq {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    (refNormRadius d σ ρ 1) ^ 2 = (d : ℝ) / snrRatio σ ρ * Real.log (1 + snrRatio σ ρ) ∧
    (refNormRadius d σ ρ 1) ^ 2 < (d : ℝ) := by
  have hlam : 0 < snrRatio σ ρ := snrRatio_pos hσ hρ
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hpeak : densityPeak d σ ρ 0 = (1 + snrRatio σ ρ) ^ ((d : ℝ) / 2) := by
    simp [densityPeak, normSq]
  have hsq : (refNormRadius d σ ρ 1) ^ 2 = (d : ℝ) / snrRatio σ ρ * Real.log (1 + snrRatio σ ρ) := by
    unfold refNormRadius
    rw [refLevel_one d hσ hρ, div_one, hpeak, Real.log_rpow (by positivity)]
    have hnn : 0 ≤ (2 / snrRatio σ ρ) * (((d : ℝ) / 2) * Real.log (1 + snrRatio σ ρ)) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
    rw [Real.sq_sqrt hnn]
    field_simp [hlam.ne']
  refine ⟨hsq, ?_⟩
  rw [hsq]
  have hlog_lt : Real.log (1 + snrRatio σ ρ) < snrRatio σ ρ := by
    have := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + snrRatio σ ρ) (by linarith)
    linarith
  have hlt := mul_lt_mul_of_pos_left hlog_lt (by positivity : 0 < (d : ℝ) / snrRatio σ ρ)
  have hcancel : (d : ℝ) / snrRatio σ ρ * snrRatio σ ρ = (d : ℝ) := div_mul_cancel₀ _ hlam.ne'
  linarith

lemma refMass_eq_integral {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    {k : ℕ} (hk : 1 ≤ k) :
    refMass d σ ρ k =
      radialPrefactor d * ∫ r in (0 : ℝ)..(refNormRadius d σ ρ k), r ^ (d - 1) * Real.exp (-r ^ 2 / 2) := by
  have hR : 0 < refNormRadius d σ ρ k := refNormRadius_pos hd hσ hρ hk
  have hmc : modeCenter σ ρ (0 : Fin d → ℝ) = 0 := by ext i; simp [modeCenter]
  have hbm : refMass d σ ρ k = ballMass d σ ρ 0 (refNormRadius d σ ρ k) := by
    unfold refMass ballMass
    rw [refSuperlevel_eq_closedBallE hd hσ hρ hk, hmc]
  rw [hbm, ballMass_eq_stdBallMass_normShift hd hσ hρ 0 hR.le, normShift_zero,
    stdBallMass_eq_integral hd 0 hR.le]
  unfold radialPrefactor
  congr 1
  refine intervalIntegral.integral_congr fun r _ => ?_
  rw [zero_mul, sphMGF_eq_sphF1_sq, zero_pow two_ne_zero, sphF1_zero, mul_one]
  congr 2; ring

lemma targetMeasure_refSuperlevel_eq_integral {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ}
    (hσ : 0 < σ) (hρ : 0 < ρ) {k : ℕ} (hk : 1 ≤ k) :
    (targetMeasure d 0 ρ (superlevelSet d σ ρ 0 (refLevel d σ ρ k))).toReal =
      radialPrefactor d * (1 + snrRatio σ ρ) ^ ((d : ℝ) / 2) *
        ∫ r in (0 : ℝ)..(refNormRadius d σ ρ k),
          r ^ (d - 1) * Real.exp (-(1 + snrRatio σ ρ) * r ^ 2 / 2) := by
  have hR : 0 < refNormRadius d σ ρ k := refNormRadius_pos hd hσ hρ hk
  have hlam : 0 < snrRatio σ ρ := snrRatio_pos hσ hρ
  set s := Real.sqrt (1 + snrRatio σ ρ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hmc : modeCenter σ ρ (0 : Fin d → ℝ) = 0 := by ext i; simp [modeCenter]
  have hcb : closedBallE (0 : Fin d → ℝ) (proposalStd σ ρ * refNormRadius d σ ρ k) =
      closedBallE (modeCenter σ ρ (0 : Fin d → ℝ)) (proposalStd σ ρ * refNormRadius d σ ρ k) := by
    rw [hmc]
  rw [refSuperlevel_eq_closedBallE hd hσ hρ hk, hcb,
    targetMeasure_closedBallE_eq_stdBallMass hd hσ hρ 0 hR.le,
    normShift_zero, zero_div, stdBallMass_eq_integral hd 0 (mul_nonneg hs_pos.le hR.le)]
  unfold radialPrefactor
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun u => u ^ (d - 1) * Real.exp (-(u ^ 2 + 0 ^ 2) / 2) * sphMGF d (0 * u))
    hs_pos.ne' (a := 0) (b := refNormRadius d σ ρ k)
  simp only [mul_zero] at hsub
  have hsub' : ∫ u in (0 : ℝ)..(s * refNormRadius d σ ρ k),
        u ^ (d - 1) * Real.exp (-(u ^ 2 + 0 ^ 2) / 2) * sphMGF d (0 * u) =
      s * ∫ r in (0 : ℝ)..(refNormRadius d σ ρ k),
        (s * r) ^ (d - 1) * Real.exp (-((s * r) ^ 2 + 0 ^ 2) / 2) * sphMGF d (0 * (s * r)) := by
    have := congrArg (s * ·) hsub
    simpa [smul_eq_mul, mul_inv_cancel_left₀ hs_pos.ne'] using this.symm
  rw [hsub', mul_assoc]
  congr 1
  have hspow : s ^ d = (1 + snrRatio σ ρ) ^ ((d : ℝ) / 2) := by
    dsimp only [s]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hspow_split : s * s ^ (d - 1) = (1 + snrRatio σ ρ) ^ ((d : ℝ) / 2) := by
    rw [← hspow]
    cases d with
    | zero => omega
    | succ m => simp [pow_succ']
  rw [← hspow_split, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ => ?_
  rw [zero_mul, sphMGF_eq_sphF1_sq, zero_pow two_ne_zero, sphF1_zero, mul_one, mul_pow, mul_pow]
  have hs2 : s ^ 2 = 1 + snrRatio σ ρ := Real.sq_sqrt (by positivity)
  rw [hs2]
  have hexp : -((1 + snrRatio σ ρ) * r ^ 2 + 0) / 2 = -(1 + snrRatio σ ρ) * r ^ 2 / 2 := by ring
  rw [hexp]; ring

/-- Equation (2.1): Exact centered radial recursion. -/
theorem refNormRadius_recursion {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-(snrRatio σ ρ / 2) * (refNormRadius d σ ρ (k + 1)) ^ 2) =
      (∫ r in (0 : ℝ)..(refNormRadius d σ ρ k),
        r ^ (d - 1) * Real.exp (-(1 + snrRatio σ ρ) * r ^ 2 / 2)) /
      (∫ r in (0 : ℝ)..(refNormRadius d σ ρ k), r ^ (d - 1) * Real.exp (-r ^ 2 / 2)) := by
  have hlam : 0 < snrRatio σ ρ := snrRatio_pos hσ hρ
  have hrp : 0 < densityPeak d σ ρ 0 := densityPeak_pos d hσ hρ 0
  have hpeak : densityPeak d σ ρ 0 = (1 + snrRatio σ ρ) ^ ((d : ℝ) / 2) := by
    simp [densityPeak, normSq]
  have hm := refSeq_strict_mono hd hσ hρ k
  have hLnext_pos : 0 < refLevel d σ ρ (k + 1) := lt_of_le_of_lt hm.1 hm.2.1
  have hLnext_lt : refLevel d σ ρ (k + 1) < densityPeak d σ ρ 0 := hm.2.2.1
  have hLnext_eq : refLevel d σ ρ (k + 1) =
      (targetMeasure d 0 ρ (superlevelSet d σ ρ 0 (refLevel d σ ρ k))).toReal / refMass d σ ρ k := by
    change refLevel d σ ρ k + survivalAt d σ ρ 0 (refLevel d σ ρ k) / refMass d σ ρ k = _
    unfold survivalAt refMass
    have hw : refMass d σ ρ k ≠ 0 := hm.2.2.2.1.ne'
    unfold refMass at hw
    field_simp [hw]
    ring
  have hlhs : Real.exp (-(snrRatio σ ρ / 2) * (refNormRadius d σ ρ (k + 1)) ^ 2) =
      refLevel d σ ρ (k + 1) / densityPeak d σ ρ 0 := by
    unfold refNormRadius
    have hlog_nn : 0 ≤ Real.log (densityPeak d σ ρ 0 / refLevel d σ ρ (k + 1)) :=
      Real.log_nonneg ((one_le_div hLnext_pos).mpr hLnext_lt.le)
    rw [Real.sq_sqrt (mul_nonneg (by positivity) hlog_nn)]
    have hsimp : -(snrRatio σ ρ / 2) *
        ((2 / snrRatio σ ρ) * Real.log (densityPeak d σ ρ 0 / refLevel d σ ρ (k + 1))) =
        -Real.log (densityPeak d σ ρ 0 / refLevel d σ ρ (k + 1)) := by field_simp [hlam.ne']
    rw [hsimp, Real.exp_neg, Real.exp_log (div_pos hrp hLnext_pos), inv_div]
  rw [hlhs, hLnext_eq, targetMeasure_refSuperlevel_eq_integral hd hσ hρ hk,
    refMass_eq_integral hd hσ hρ hk, hpeak]
  have hpref : radialPrefactor d ≠ 0 := (radialPrefactor_pos hd).ne'
  have h1lam : (1 + snrRatio σ ρ) ^ ((d : ℝ) / 2) ≠ 0 := (by positivity : 0 < (1 + snrRatio σ ρ) ^ ((d : ℝ) / 2)).ne'
  have hint_pos : 0 < ∫ r in (0 : ℝ)..(refNormRadius d σ ρ k), r ^ (d - 1) * Real.exp (-r ^ 2 / 2) := by
    have hmass := hm.2.2.2.1
    rw [refMass_eq_integral hd hσ hρ hk] at hmass
    exact pos_of_mul_pos_right hmass (radialPrefactor_pos hd).le
  field_simp [hpref, h1lam, hint_pos.ne']

/-! ### Strict `d / (d + 2)` Contraction (Eq. 2.2) -/

/-- Equation (2.2): Strict geometric squared-radius contraction `R_{k+1}² < (d / (d + 2)) R_k²`. -/
theorem refNormRadius_succ_sq_lt {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    {k : ℕ} (hk : 1 ≤ k) :
    (refNormRadius d σ ρ (k + 1)) ^ 2 <
      ((d : ℝ) / ((d : ℝ) + 2)) * (refNormRadius d σ ρ k) ^ 2 := by
  set R := refNormRadius d σ ρ k
  have hR : 0 < R := refNormRadius_pos hd hσ hρ hk
  have hlam : 0 < snrRatio σ ρ := snrRatio_pos hσ hρ
  set I0 := ∫ r in (0 : ℝ)..R, r ^ (d - 1) * Real.exp (-r ^ 2 / 2)
  set I2 := ∫ r in (0 : ℝ)..R, r ^ (d + 1) * Real.exp (-r ^ 2 / 2)
  set Ie := ∫ r in (0 : ℝ)..R, r ^ (d - 1) * Real.exp (-(1 + snrRatio σ ρ) * r ^ 2 / 2)
  have hI0_pos : 0 < I0 := by
    have hm := (refSeq_strict_mono hd hσ hρ k).2.2.2.1
    rw [refMass_eq_integral hd hσ hρ hk] at hm
    exact pos_of_mul_pos_right hm (radialPrefactor_pos hd).le
  -- Step 1: Strict Jensen gives exp(-(λ/2) (I2 / I0)) < Ie / I0, hence R_{k+1}² < I2 / I0
  set y₀ : ℝ := I2 / I0
  set c : ℝ := snrRatio σ ρ / 2
  have hc : 0 < c := half_pos hlam
  let gap : ℝ → ℝ := fun r =>
    r ^ (d - 1) * Real.exp (-r ^ 2 / 2) *
      (Real.exp (-c * r ^ 2) - Real.exp (-c * y₀) * (1 - c * (r ^ 2 - y₀)))
  have hgap_nn : ∀ r ∈ Ioo (0 : ℝ) R, 0 ≤ gap r := by
    intro r hr
    have h1 : 1 - c * (r ^ 2 - y₀) ≤ Real.exp (-c * (r ^ 2 - y₀)) := by
      linarith [Real.add_one_le_exp (-c * (r ^ 2 - y₀))]
    have h2 : Real.exp (-c * y₀) * (1 - c * (r ^ 2 - y₀)) ≤ Real.exp (-c * r ^ 2) := by
      calc Real.exp (-c * y₀) * (1 - c * (r ^ 2 - y₀))
          ≤ Real.exp (-c * y₀) * Real.exp (-c * (r ^ 2 - y₀)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp (-c * r ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    have hr0 : 0 ≤ r := hr.1.le
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h2)
  have hgap_pos_at : ∀ r ∈ Ioo (0 : ℝ) R, r ^ 2 ≠ y₀ → 0 < gap r := by
    intro r hr hne
    have hne0 : -c * (r ^ 2 - y₀) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc.ne') (sub_ne_zero.mpr hne)
    have h1 : 1 - c * (r ^ 2 - y₀) < Real.exp (-c * (r ^ 2 - y₀)) := by
      linarith [Real.add_one_lt_exp hne0]
    have h2 : Real.exp (-c * y₀) * (1 - c * (r ^ 2 - y₀)) < Real.exp (-c * r ^ 2) := by
      calc Real.exp (-c * y₀) * (1 - c * (r ^ 2 - y₀))
          < Real.exp (-c * y₀) * Real.exp (-c * (r ^ 2 - y₀)) :=
            mul_lt_mul_of_pos_left h1 (Real.exp_pos _)
        _ = Real.exp (-c * r ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    have hr0 : 0 < r := hr.1
    exact mul_pos (by positivity) (sub_pos.mpr h2)
  have hex_r₀ : ∃ r₀ ∈ Ioo (0 : ℝ) R, 0 < gap r₀ := by
    by_cases h : (R / 4) ^ 2 = y₀
    · exact ⟨R / 2, ⟨by linarith, by linarith⟩, hgap_pos_at (R / 2) ⟨by linarith, by linarith⟩ (by nlinarith)⟩
    · exact ⟨R / 4, ⟨by linarith, by linarith⟩, hgap_pos_at (R / 4) ⟨by linarith, by linarith⟩ h⟩
  have hgap_cont : Continuous gap := by unfold gap; fun_prop
  have hgap_int_pos : 0 < ∫ r in (0 : ℝ)..R, gap r := by
    rcases hex_r₀ with ⟨r₀, hr₀_mem, hgr₀⟩
    rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
    have hnhds : { r | gap r₀ / 2 < gap r } ∈ 𝓝 r₀ :=
      hgap_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hgr₀))
    rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds (isOpen_Ioo.mem_nhds hr₀_mem))
      with ⟨δ, hδ, hball⟩
    let a := r₀ - δ / 2
    let b := r₀ + δ / 2
    have hsub : Icc a b ⊆ Ioo (0 : ℝ) R := fun r hr => by
      dsimp only [a, b] at hr
      have hdist : dist r r₀ < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
      exact (hball hdist).2
    have hlow : ∀ r ∈ Icc a b, gap r₀ / 2 ≤ gap r := fun r hr => by
      dsimp only [a, b] at hr
      have hdist : dist r r₀ < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
      exact (hball hdist).1.le
    have h1 : ∫ _r in Icc a b, (gap r₀ / 2) ≤ ∫ r in Icc a b, gap r :=
      setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        (hgap_cont.integrableOn_Icc) measurableSet_Icc hlow
    have h2 : ∫ r in Icc a b, gap r ≤ ∫ r in Ioo (0 : ℝ) R, gap r :=
      setIntegral_mono_set (hgap_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo hgap_nn) (Eventually.of_forall hsub)
    have hval : ∫ _r in Icc a b, (gap r₀ / 2) = δ * (gap r₀ / 2) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc,
        show b - a = δ by dsimp [a, b]; ring, ENNReal.toReal_ofReal hδ.le, smul_eq_mul]
    linarith [mul_pos hδ (half_pos hgr₀)]
  have hgap_eval : ∫ r in (0 : ℝ)..R, gap r = Ie - Real.exp (-c * y₀) * I0 := by
    have hrew : ∀ r : ℝ, gap r =
        r ^ (d - 1) * Real.exp (-(1 + snrRatio σ ρ) * r ^ 2 / 2) -
        Real.exp (-c * y₀) * ((1 + c * y₀) * (r ^ (d - 1) * Real.exp (-r ^ 2 / 2)) -
          c * (r ^ (d + 1) * Real.exp (-r ^ 2 / 2))) := by
      intro r
      dsimp only [gap, c]
      have hexp : Real.exp (-r ^ 2 / 2) * Real.exp (-(snrRatio σ ρ / 2) * r ^ 2) =
          Real.exp (-(1 + snrRatio σ ρ) * r ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring
      have hpow : r ^ (d - 1) * r ^ 2 = r ^ (d + 1) := by
        rw [← pow_add]; congr 1; omega
      calc r ^ (d - 1) * Real.exp (-r ^ 2 / 2) *
            (Real.exp (-(snrRatio σ ρ / 2) * r ^ 2) -
              Real.exp (-(snrRatio σ ρ / 2) * y₀) * (1 - snrRatio σ ρ / 2 * (r ^ 2 - y₀)))
          = r ^ (d - 1) * (Real.exp (-r ^ 2 / 2) * Real.exp (-(snrRatio σ ρ / 2) * r ^ 2)) -
            Real.exp (-(snrRatio σ ρ / 2) * y₀) *
              ((1 + snrRatio σ ρ / 2 * y₀) * (r ^ (d - 1) * Real.exp (-r ^ 2 / 2)) -
                snrRatio σ ρ / 2 * ((r ^ (d - 1) * r ^ 2) * Real.exp (-r ^ 2 / 2))) := by ring
        _ = _ := by rw [hexp, hpow]
    simp_rw [hrew]
    rw [intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun r : ℝ =>
            r ^ (d - 1) * Real.exp (-(1 + snrRatio σ ρ) * r ^ 2 / 2)).intervalIntegrable 0 R)
          ((by fun_prop : Continuous fun r : ℝ =>
            Real.exp (-c * y₀) * ((1 + c * y₀) * (r ^ (d - 1) * Real.exp (-r ^ 2 / 2)) -
              c * (r ^ (d + 1) * Real.exp (-r ^ 2 / 2)))).intervalIntegrable 0 R),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun r : ℝ =>
            (1 + c * y₀) * (r ^ (d - 1) * Real.exp (-r ^ 2 / 2))).intervalIntegrable 0 R)
          ((by fun_prop : Continuous fun r : ℝ =>
            c * (r ^ (d + 1) * Real.exp (-r ^ 2 / 2))).intervalIntegrable 0 R),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change Ie - Real.exp (-c * y₀) * ((1 + c * y₀) * I0 - c * I2) = Ie - Real.exp (-c * y₀) * I0
    have hy0_mul : y₀ * I0 = I2 := div_mul_cancel₀ I2 hI0_pos.ne'
    have hcancel : (1 + c * y₀) * I0 - c * I2 = I0 := by linarith [show c * (y₀ * I0) = c * I2 by rw [hy0_mul]]
    rw [hcancel]
  have hjensen : (refNormRadius d σ ρ (k + 1)) ^ 2 < y₀ := by
    have hgt : Real.exp (-c * y₀) < Ie / I0 := by
      rw [lt_div_iff₀ hI0_pos]; linarith
    have hrec := refNormRadius_recursion hd hσ hρ hk
    change Real.exp (-c * (refNormRadius d σ ρ (k + 1)) ^ 2) = Ie / I0 at hrec
    rw [← hrec, Real.exp_lt_exp] at hgt
    nlinarith
  -- Step 2: 1D Chebyshev centering gives I2 < (d / (d + 2)) * R² * I0
  set r₀ : ℝ := Real.sqrt ((d : ℝ) / ((d : ℝ) + 2)) * R
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hr₀_pos : 0 < r₀ := mul_pos (Real.sqrt_pos.mpr (by positivity)) hR
  have hr₀_lt : r₀ < R := by
    have hlt1 : Real.sqrt ((d : ℝ) / ((d : ℝ) + 2)) < 1 :=
      (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow, div_lt_one (by positivity)]; linarith)
    nlinarith
  have hr₀_sq : r₀ ^ 2 = ((d : ℝ) / ((d : ℝ) + 2)) * R ^ 2 := by
    dsimp only [r₀]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hzero_int : ∫ r in (0 : ℝ)..R, (r ^ 2 - r₀ ^ 2) * r ^ (d - 1) = 0 := by
    have hrew : ∀ r : ℝ, (r ^ 2 - r₀ ^ 2) * r ^ (d - 1) = r ^ (d + 1) - r₀ ^ 2 * r ^ (d - 1) := by
      intro r
      have hpow : r ^ 2 * r ^ (d - 1) = r ^ (d + 1) := by rw [← pow_add]; congr 1; omega
      linarith
    simp_rw [hrew]
    rw [intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun r : ℝ => r ^ (d + 1)).intervalIntegrable 0 R)
          ((by fun_prop : Continuous fun r : ℝ => r₀ ^ 2 * r ^ (d - 1)).intervalIntegrable 0 R),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow,
      zero_pow (by omega), zero_pow (by omega), sub_zero, sub_zero, hr₀_sq]
    have h1 : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
      have : d - 1 + 1 = d := by omega
      exact_mod_cast this
    have h2 : ((d + 1 : ℕ) : ℝ) + 1 = (d : ℝ) + 2 := by push_cast; ring
    have hpowR : R ^ (d - 1 + 1) = R ^ d := by congr 1; omega
    have hpowR2 : R ^ (d + 1 + 1) = R ^ 2 * R ^ d := by rw [← pow_add]; congr 1; omega
    rw [h1, h2, hpowR, hpowR2]
    field_simp [hd_pos.ne', (by positivity : (0 : ℝ) < (d : ℝ) + 2).ne']
    ring
  let cheb : ℝ → ℝ := fun r =>
    (r ^ 2 - r₀ ^ 2) * r ^ (d - 1) * (Real.exp (-r₀ ^ 2 / 2) - Real.exp (-r ^ 2 / 2))
  have hcheb_nn : ∀ r ∈ Ioo (0 : ℝ) R, 0 ≤ cheb r := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1.le
    rcases le_total r r₀ with hle | hge
    · have h1 : r ^ 2 - r₀ ^ 2 ≤ 0 := by nlinarith
      have h2 : Real.exp (-r₀ ^ 2 / 2) - Real.exp (-r ^ 2 / 2) ≤ 0 :=
        sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith))
      have h3 : (r ^ 2 - r₀ ^ 2) * (Real.exp (-r₀ ^ 2 / 2) - Real.exp (-r ^ 2 / 2)) ≥ 0 :=
        mul_nonneg_of_nonpos_of_nonpos h1 h2
      dsimp only [cheb]
      nlinarith [pow_nonneg hr0 (d - 1)]
    · have h1 : 0 ≤ r ^ 2 - r₀ ^ 2 := by nlinarith
      have h2 : 0 ≤ Real.exp (-r₀ ^ 2 / 2) - Real.exp (-r ^ 2 / 2) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
      dsimp only [cheb]; positivity
  have hcheb_pos_at : 0 < cheb (r₀ / 2) := by
    have h1 : (r₀ / 2) ^ 2 - r₀ ^ 2 < 0 := by nlinarith
    have h2 : Real.exp (-r₀ ^ 2 / 2) - Real.exp (-(r₀ / 2) ^ 2 / 2) < 0 :=
      sub_neg.mpr (Real.exp_lt_exp.mpr (by nlinarith))
    dsimp only [cheb]
    have h3 : 0 < ((r₀ / 2) ^ 2 - r₀ ^ 2) * (Real.exp (-r₀ ^ 2 / 2) - Real.exp (-(r₀ / 2) ^ 2 / 2)) :=
      mul_pos_of_neg_of_neg h1 h2
    have h4 : 0 < (r₀ / 2) ^ (d - 1) := by positivity
    nlinarith
  have hcheb_cont : Continuous cheb := by unfold cheb; fun_prop
  have hcheb_int_pos : 0 < ∫ r in (0 : ℝ)..R, cheb r := by
    have hr_mem : r₀ / 2 ∈ Ioo (0 : ℝ) R := ⟨by linarith, by linarith⟩
    rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
    have hnhds : { r | cheb (r₀ / 2) / 2 < cheb r } ∈ 𝓝 (r₀ / 2) :=
      hcheb_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hcheb_pos_at))
    rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds (isOpen_Ioo.mem_nhds hr_mem))
      with ⟨δ, hδ, hball⟩
    let a := r₀ / 2 - δ / 2
    let b := r₀ / 2 + δ / 2
    have hsub : Icc a b ⊆ Ioo (0 : ℝ) R := fun r hr => by
      dsimp only [a, b] at hr
      have hdist : dist r (r₀ / 2) < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
      exact (hball hdist).2
    have hlow : ∀ r ∈ Icc a b, cheb (r₀ / 2) / 2 ≤ cheb r := fun r hr => by
      dsimp only [a, b] at hr
      have hdist : dist r (r₀ / 2) < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
      exact (hball hdist).1.le
    have h1 : ∫ _r in Icc a b, (cheb (r₀ / 2) / 2) ≤ ∫ r in Icc a b, cheb r :=
      setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        hcheb_cont.integrableOn_Icc measurableSet_Icc hlow
    have h2 : ∫ r in Icc a b, cheb r ≤ ∫ r in Ioo (0 : ℝ) R, cheb r :=
      setIntegral_mono_set (hcheb_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo hcheb_nn) (Eventually.of_forall hsub)
    have hval : ∫ _r in Icc a b, (cheb (r₀ / 2) / 2) = δ * (cheb (r₀ / 2) / 2) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc,
        show b - a = δ by dsimp [a, b]; ring, ENNReal.toReal_ofReal hδ.le, smul_eq_mul]
    linarith [mul_pos hδ (half_pos hcheb_pos_at)]
  have hcheb_eval : ∫ r in (0 : ℝ)..R, cheb r = r₀ ^ 2 * I0 - I2 := by
    have hrew : ∀ r : ℝ, cheb r =
        Real.exp (-r₀ ^ 2 / 2) * ((r ^ 2 - r₀ ^ 2) * r ^ (d - 1)) -
        (r ^ (d + 1) * Real.exp (-r ^ 2 / 2) - r₀ ^ 2 * (r ^ (d - 1) * Real.exp (-r ^ 2 / 2))) := by
      intro r
      have hpow : r ^ 2 * r ^ (d - 1) = r ^ (d + 1) := by rw [← pow_add]; congr 1; omega
      dsimp only [cheb]
      calc (r ^ 2 - r₀ ^ 2) * r ^ (d - 1) * (Real.exp (-r₀ ^ 2 / 2) - Real.exp (-r ^ 2 / 2))
          = Real.exp (-r₀ ^ 2 / 2) * ((r ^ 2 - r₀ ^ 2) * r ^ (d - 1)) -
            ((r ^ 2 * r ^ (d - 1)) * Real.exp (-r ^ 2 / 2) - r₀ ^ 2 * (r ^ (d - 1) * Real.exp (-r ^ 2 / 2))) := by ring
        _ = _ := by rw [hpow]
    simp_rw [hrew]
    rw [intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun r : ℝ =>
            Real.exp (-r₀ ^ 2 / 2) * ((r ^ 2 - r₀ ^ 2) * r ^ (d - 1))).intervalIntegrable 0 R)
          ((by fun_prop : Continuous fun r : ℝ =>
            r ^ (d + 1) * Real.exp (-r ^ 2 / 2) - r₀ ^ 2 * (r ^ (d - 1) * Real.exp (-r ^ 2 / 2))).intervalIntegrable 0 R),
      intervalIntegral.integral_const_mul, hzero_int, mul_zero, zero_sub,
      intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun r : ℝ =>
            r ^ (d + 1) * Real.exp (-r ^ 2 / 2)).intervalIntegrable 0 R)
          ((by fun_prop : Continuous fun r : ℝ =>
            r₀ ^ 2 * (r ^ (d - 1) * Real.exp (-r ^ 2 / 2))).intervalIntegrable 0 R),
      intervalIntegral.integral_const_mul]
    change -(I2 - r₀ ^ 2 * I0) = r₀ ^ 2 * I0 - I2
    ring
  have hI2_lt : y₀ < ((d : ℝ) / ((d : ℝ) + 2)) * R ^ 2 := by
    rw [← hr₀_sq]
    dsimp only [y₀]
    rw [div_lt_iff₀ hI0_pos]
    linarith
  exact lt_trans hjensen hI2_lt

/-! ### Exponential Mass Upper Bound (Eq. 2.3) and Positive Limit `C_*(d, λ)` -/

lemma refNormRadius_sq_le_geom {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (j : ℕ) :
    (refNormRadius d σ ρ (j + 1)) ^ 2 ≤
      (refNormRadius d σ ρ 1) ^ 2 * ((d : ℝ) / ((d : ℝ) + 2)) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep := refNormRadius_succ_sq_lt hd hσ hρ (k := j + 1) (by omega)
    have hfac : 0 < (d : ℝ) / ((d : ℝ) + 2) := by positivity
    calc (refNormRadius d σ ρ (j + 2)) ^ 2
        ≤ ((d : ℝ) / ((d : ℝ) + 2)) * (refNormRadius d σ ρ (j + 1)) ^ 2 := hstep.le
      _ ≤ ((d : ℝ) / ((d : ℝ) + 2)) *
            ((refNormRadius d σ ρ 1) ^ 2 * ((d : ℝ) / ((d : ℝ) + 2)) ^ j) :=
          mul_le_mul_of_nonneg_left ih hfac.le
      _ = (refNormRadius d σ ρ 1) ^ 2 * ((d : ℝ) / ((d : ℝ) + 2)) ^ (j + 1) := by
          rw [pow_succ]; ring

lemma refMass_lt_volume {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    {k : ℕ} (hk : 1 ≤ k) :
    refMass d σ ρ k <
      (refNormRadius d σ ρ k) ^ d / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1)) := by
  set R := refNormRadius d σ ρ k
  have hR : 0 < R := refNormRadius_pos hd hσ hρ hk
  rw [refMass_eq_integral hd hσ hρ hk]
  have hint_lt : ∫ r in (0 : ℝ)..R, r ^ (d - 1) * Real.exp (-r ^ 2 / 2) < R ^ d / (d : ℝ) := by
    have hpow_int : ∫ r in (0 : ℝ)..R, r ^ (d - 1) = R ^ d / (d : ℝ) := by
      rw [integral_pow, zero_pow (by omega), sub_zero]
      have h1 : d - 1 + 1 = d := by omega
      have h2 : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast h1
      rw [h1, h2]
    rw [← hpow_int, ← sub_pos, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun r : ℝ => r ^ (d - 1)).intervalIntegrable 0 R)
      ((by fun_prop : Continuous fun r : ℝ => r ^ (d - 1) * Real.exp (-r ^ 2 / 2)).intervalIntegrable 0 R)]
    let g : ℝ → ℝ := fun r => r ^ (d - 1) - r ^ (d - 1) * Real.exp (-r ^ 2 / 2)
    have hg_cont : Continuous g := by unfold g; fun_prop
    have hg_nn : ∀ r ∈ Ioo (0 : ℝ) R, 0 ≤ g r := fun r hr => by
      dsimp only [g]
      have hexp : Real.exp (-r ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hr0 : 0 ≤ r := hr.1.le
      nlinarith [pow_nonneg hr0 (d - 1)]
    have hg_pos : 0 < g (R / 2) := by
      dsimp only [g]
      have hexp : Real.exp (-(R / 2) ^ 2 / 2) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have hrp : 0 < (R / 2) ^ (d - 1) := by positivity
      nlinarith
    rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
    have hnhds : { r | g (R / 2) / 2 < g r } ∈ 𝓝 (R / 2) :=
      hg_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hg_pos))
    rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds
        (isOpen_Ioo.mem_nhds (show R / 2 ∈ Ioo (0 : ℝ) R from ⟨by linarith, by linarith⟩)))
      with ⟨δ, hδ, hball⟩
    let a := R / 2 - δ / 2
    let b := R / 2 + δ / 2
    have hsub : Icc a b ⊆ Ioo (0 : ℝ) R := fun r hr => by
      dsimp only [a, b] at hr
      have hdist : dist r (R / 2) < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
      exact (hball hdist).2
    have hlow : ∀ r ∈ Icc a b, g (R / 2) / 2 ≤ g r := fun r hr => by
      dsimp only [a, b] at hr
      have hdist : dist r (R / 2) < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
      exact (hball hdist).1.le
    have h1 : ∫ _r in Icc a b, (g (R / 2) / 2) ≤ ∫ r in Icc a b, g r :=
      setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        hg_cont.integrableOn_Icc measurableSet_Icc hlow
    have h2 : ∫ r in Icc a b, g r ≤ ∫ r in Ioo (0 : ℝ) R, g r :=
      setIntegral_mono_set (hg_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo hg_nn) (Eventually.of_forall hsub)
    have hval : ∫ _r in Icc a b, (g (R / 2) / 2) = δ * (g (R / 2) / 2) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc,
        show b - a = δ by dsimp [a, b]; ring, ENNReal.toReal_ofReal hδ.le, smul_eq_mul]
    linarith [mul_pos hδ (half_pos hg_pos)]
  have hlt := mul_lt_mul_of_pos_left hint_lt (radialPrefactor_pos hd)
  refine lt_of_lt_of_eq hlt ?_
  unfold radialPrefactor
  have hG : Real.Gamma ((d : ℝ) / 2 + 1) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  rw [hG]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hGd : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2p : (0 : ℝ) < 2 ^ ((d : ℝ) / 2) := by positivity
  field_simp [hd_pos.ne', hGd.ne', h2p.ne']

lemma refMass_ge_exp_volume {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-(refNormRadius d σ ρ k) ^ 2 / 2) *
      ((refNormRadius d σ ρ k) ^ d / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1))) ≤
      refMass d σ ρ k := by
  set R := refNormRadius d σ ρ k
  have hR : 0 < R := refNormRadius_pos hd hσ hρ hk
  rw [refMass_eq_integral hd hσ hρ hk]
  have hint_ge : Real.exp (-R ^ 2 / 2) * (R ^ d / (d : ℝ)) ≤
      ∫ r in (0 : ℝ)..R, r ^ (d - 1) * Real.exp (-r ^ 2 / 2) := by
    have hpow_int : ∫ r in (0 : ℝ)..R, r ^ (d - 1) * Real.exp (-R ^ 2 / 2) =
        Real.exp (-R ^ 2 / 2) * (R ^ d / (d : ℝ)) := by
      rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (by omega), sub_zero]
      have h1 : d - 1 + 1 = d := by omega
      have h2 : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast h1
      rw [h1, h2, mul_comm]
    rw [← hpow_int]
    refine intervalIntegral.integral_mono_on hR.le
      ((by fun_prop : Continuous fun r : ℝ => r ^ (d - 1) * Real.exp (-R ^ 2 / 2)).intervalIntegrable 0 R)
      ((by fun_prop : Continuous fun r : ℝ => r ^ (d - 1) * Real.exp (-r ^ 2 / 2)).intervalIntegrable 0 R)
      fun r hr => ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hr.1, hr.2]))
      (pow_nonneg hr.1 (d - 1))
  have hle := mul_le_mul_of_nonneg_left hint_ge (radialPrefactor_pos hd).le
  refine le_trans ?_ hle
  apply le_of_eq
  unfold radialPrefactor
  have hG : Real.Gamma ((d : ℝ) / 2 + 1) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  rw [hG]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hGd : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2p : (0 : ℝ) < 2 ^ ((d : ℝ) / 2) := by positivity
  field_simp [hd_pos.ne', hGd.ne', h2p.ne']

/-- Equation (2.3): Exponential upper bound on centered reference masses `w_{j+1}`. -/
theorem refMass_exp_bound {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (j : ℕ) :
    refMass d σ ρ (j + 1) <
      ballConst d * (Real.log (1 + snrRatio σ ρ) / snrRatio σ ρ) ^ ((d : ℝ) / 2) *
        Real.exp (-gammaRate d * (j : ℝ)) ∧
    ballConst d * (Real.log (1 + snrRatio σ ρ) / snrRatio σ ρ) ^ ((d : ℝ) / 2) *
        Real.exp (-gammaRate d * (j : ℝ)) <
      ballConst d * Real.exp (-gammaRate d * (j : ℝ)) := by
  have hlam : 0 < snrRatio σ ρ := snrRatio_pos hσ hρ
  have hlog_pos : 0 < Real.log (1 + snrRatio σ ρ) := Real.log_pos (by linarith)
  have hlog_lt : Real.log (1 + snrRatio σ ρ) / snrRatio σ ρ < 1 := by
    rw [div_lt_one hlam]
    linarith [Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + snrRatio σ ρ) (by linarith)]
  have hvol := refMass_lt_volume hd hσ hρ (k := j + 1) (by omega)
  have hR_le := refNormRadius_sq_le_geom hd hσ hρ j
  have hR1 := (refNormRadius_one_sq hd hσ hρ).1
  have hR_pos := refNormRadius_pos hd hσ hρ (k := j + 1) (by omega)
  have hRd_le : (refNormRadius d σ ρ (j + 1)) ^ d ≤
      ((d : ℝ) * (Real.log (1 + snrRatio σ ρ) / snrRatio σ ρ)) ^ ((d : ℝ) / 2) *
        Real.exp (-gammaRate d * (j : ℝ)) := by
    have hpow_eq : (refNormRadius d σ ρ (j + 1)) ^ d =
        ((refNormRadius d σ ρ (j + 1)) ^ 2) ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hR_pos.le, Nat.cast_ofNat]
      have : (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) := by ring
      rw [this, Real.rpow_natCast]
    rw [hR1] at hR_le
    rw [hpow_eq]
    have hrew : (d : ℝ) / snrRatio σ ρ * Real.log (1 + snrRatio σ ρ) * ((d : ℝ) / ((d : ℝ) + 2)) ^ j =
        ((d : ℝ) * (Real.log (1 + snrRatio σ ρ) / snrRatio σ ρ)) * ((d : ℝ) / ((d : ℝ) + 2)) ^ j := by ring
    rw [hrew] at hR_le
    have hrpow_le := Real.rpow_le_rpow (sq_nonneg _) hR_le (by positivity : 0 ≤ (d : ℝ) / 2)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hrpow_le
    have hgeom : (((d : ℝ) / ((d : ℝ) + 2)) ^ j) ^ ((d : ℝ) / 2) = Real.exp (-gammaRate d * (j : ℝ)) := by
      rw [← Real.rpow_natCast _ j, ← Real.rpow_mul (by positivity), mul_comm (j : ℝ),
        Real.rpow_mul (by positivity), ← exp_neg_gammaRate_eq hd, Real.rpow_natCast,
        ← Real.exp_nat_mul]
      congr 1; ring
    rwa [hgeom] at hrpow_le
  have hfirst : refMass d σ ρ (j + 1) <
      ballConst d * (Real.log (1 + snrRatio σ ρ) / snrRatio σ ρ) ^ ((d : ℝ) / 2) *
        Real.exp (-gammaRate d * (j : ℝ)) := by
    refine lt_of_lt_of_le hvol ?_
    have hGpos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hden_pos : 0 < 2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1) := by positivity
    calc (refNormRadius d σ ρ (j + 1)) ^ d / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1))
        ≤ (((d : ℝ) * (Real.log (1 + snrRatio σ ρ) / snrRatio σ ρ)) ^ ((d : ℝ) / 2) *
            Real.exp (-gammaRate d * (j : ℝ))) /
            (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1)) :=
          div_le_div_of_nonneg_right hRd_le hden_pos.le
      _ = ballConst d * (Real.log (1 + snrRatio σ ρ) / snrRatio σ ρ) ^ ((d : ℝ) / 2) *
            Real.exp (-gammaRate d * (j : ℝ)) := by
          unfold ballConst
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.div_rpow (by positivity) zero_le_two]
          field_simp [hGpos.ne', (by positivity : (0 : ℝ) < 2 ^ ((d : ℝ) / 2)).ne']
  have hsecond :
      ballConst d * (Real.log (1 + snrRatio σ ρ) / snrRatio σ ρ) ^ ((d : ℝ) / 2) *
        Real.exp (-gammaRate d * (j : ℝ)) <
      ballConst d * Real.exp (-gammaRate d * (j : ℝ)) := by
    have hrpow_lt : (Real.log (1 + snrRatio σ ρ) / snrRatio σ ρ) ^ ((d : ℝ) / 2) < 1 :=
      Real.rpow_lt_one (by positivity) hlog_lt (by positivity)
    have h1 : 0 < ballConst d := ballConst_pos hd
    have h2 : 0 < Real.exp (-gammaRate d * (j : ℝ)) := Real.exp_pos _
    nlinarith [mul_pos h1 h2]
  exact ⟨hfirst, hsecond⟩

/-- Positive asymptotic limit `C_*(d, λ) = lim_{k→∞} e^{γ_d k} w_k > 0`. -/
theorem refMass_asymptotic_limit {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    ∃ Cstar : ℝ, 0 < Cstar ∧
      Tendsto (fun k : ℕ => Real.exp (gammaRate d * (k : ℝ)) * refMass d σ ρ k)
        atTop (nhds Cstar) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlam : 0 < snrRatio σ ρ := snrRatio_pos hσ hρ
  -- Contraction ratio q = d / (d + 2) ∈ (0, 1)
  set q : ℝ := (d : ℝ) / ((d : ℝ) + 2)
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := by dsimp [q]; rw [div_lt_one (by positivity)]; linarith
  -- Lower bound R_{k+1}² ≥ q R_k² (1 - A R_k²) whenever R_k² ≤ 1
  set A : ℝ := (1 + snrRatio σ ρ) ^ 2 * ((d : ℝ) + 2) / (4 * snrRatio σ ρ * ((d : ℝ) + 4))
  have hA_pos : 0 < A := by positivity
  have hR_lower : ∀ k : ℕ, 1 ≤ k → (refNormRadius d σ ρ k) ^ 2 ≤ 1 →
      q * (refNormRadius d σ ρ k) ^ 2 * (1 - A * (refNormRadius d σ ρ k) ^ 2) ≤
        (refNormRadius d σ ρ (k + 1)) ^ 2 := by
    intro k hk hR1
    set R := refNormRadius d σ ρ k
    have hR : 0 < R := refNormRadius_pos hd hσ hρ hk
    have hnum_le : ∫ r in (0 : ℝ)..R, r ^ (d - 1) * Real.exp (-(1 + snrRatio σ ρ) * r ^ 2 / 2) ≤
        (R ^ d / (d : ℝ)) * (1 - (1 + snrRatio σ ρ) * (d : ℝ) / (2 * ((d : ℝ) + 2)) * R ^ 2 +
          (1 + snrRatio σ ρ) ^ 2 * (d : ℝ) / (8 * ((d : ℝ) + 4)) * R ^ 4) := by
      have hquad : ∫ r in (0 : ℝ)..R, r ^ (d - 1) * Real.exp (-(1 + snrRatio σ ρ) * r ^ 2 / 2) ≤
          ∫ r in (0 : ℝ)..R,
            (r ^ (d - 1) - ((1 + snrRatio σ ρ) / 2) * r ^ (d + 1) +
              ((1 + snrRatio σ ρ) ^ 2 / 8) * r ^ (d + 3)) := by
        refine intervalIntegral.integral_mono_on hR.le
          ((by fun_prop : Continuous fun r : ℝ =>
            r ^ (d - 1) * Real.exp (-(1 + snrRatio σ ρ) * r ^ 2 / 2)).intervalIntegrable 0 R)
          ((by fun_prop : Continuous fun r : ℝ =>
            r ^ (d - 1) - ((1 + snrRatio σ ρ) / 2) * r ^ (d + 1) +
              ((1 + snrRatio σ ρ) ^ 2 / 8) * r ^ (d + 3)).intervalIntegrable 0 R)
          fun r hr => ?_
        have hx := exp_neg_le_quadratic (x := (1 + snrRatio σ ρ) * r ^ 2 / 2) (by positivity)
        have hexp_eq : -((1 + snrRatio σ ρ) * r ^ 2 / 2) = -(1 + snrRatio σ ρ) * r ^ 2 / 2 := by ring
        rw [hexp_eq] at hx
        have hmul := mul_le_mul_of_nonneg_left hx (pow_nonneg hr.1 (d - 1))
        have hp1 : r ^ (d - 1) * r ^ 2 = r ^ (d + 1) := by rw [← pow_add]; congr 1; omega
        have hp2 : r ^ (d - 1) * r ^ 4 = r ^ (d + 3) := by rw [← pow_add]; congr 1; omega
        calc r ^ (d - 1) * Real.exp (-(1 + snrRatio σ ρ) * r ^ 2 / 2)
            ≤ r ^ (d - 1) * (1 - (1 + snrRatio σ ρ) * r ^ 2 / 2 +
                ((1 + snrRatio σ ρ) * r ^ 2 / 2) ^ 2 / 2) := hmul
          _ = r ^ (d - 1) - ((1 + snrRatio σ ρ) / 2) * (r ^ (d - 1) * r ^ 2) +
                ((1 + snrRatio σ ρ) ^ 2 / 8) * (r ^ (d - 1) * r ^ 4) := by ring
          _ = _ := by rw [hp1, hp2]
      refine le_trans hquad (le_of_eq ?_)
      rw [intervalIntegral.integral_add
            ((by fun_prop : Continuous fun r : ℝ =>
              r ^ (d - 1) - ((1 + snrRatio σ ρ) / 2) * r ^ (d + 1)).intervalIntegrable 0 R)
            ((by fun_prop : Continuous fun r : ℝ =>
              ((1 + snrRatio σ ρ) ^ 2 / 8) * r ^ (d + 3)).intervalIntegrable 0 R),
        intervalIntegral.integral_sub
            ((by fun_prop : Continuous fun r : ℝ => r ^ (d - 1)).intervalIntegrable 0 R)
            ((by fun_prop : Continuous fun r : ℝ =>
              ((1 + snrRatio σ ρ) / 2) * r ^ (d + 1)).intervalIntegrable 0 R),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_pow, integral_pow,
        zero_pow (by omega), zero_pow (by omega), zero_pow (by omega),
        sub_zero, sub_zero, sub_zero]
      have hc0 : d - 1 + 1 = d := by omega
      have hcast0 : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hc0
      have hcast2 : ((d + 1 : ℕ) : ℝ) + 1 = (d : ℝ) + 2 := by push_cast; ring
      have hcast4 : ((d + 3 : ℕ) : ℝ) + 1 = (d : ℝ) + 4 := by push_cast; ring
      have hR2 : R ^ (d + 1 + 1) = R ^ d * R ^ 2 := by rw [← pow_add]
      have hR4 : R ^ (d + 3 + 1) = R ^ d * R ^ 4 := by rw [← pow_add]
      rw [hc0, hcast0, hcast2, hcast4, hR2, hR4]
      field_simp [hd_pos.ne', (by positivity : (0 : ℝ) < (d : ℝ) + 2).ne',
        (by positivity : (0 : ℝ) < (d : ℝ) + 4).ne']
    have hden_ge : (R ^ d / (d : ℝ)) * (1 - (d : ℝ) / (2 * ((d : ℝ) + 2)) * R ^ 2) ≤
        ∫ r in (0 : ℝ)..R, r ^ (d - 1) * Real.exp (-r ^ 2 / 2) := by
      have hlin : ∫ r in (0 : ℝ)..R, (r ^ (d - 1) - (1 / 2 : ℝ) * r ^ (d + 1)) ≤
          ∫ r in (0 : ℝ)..R, r ^ (d - 1) * Real.exp (-r ^ 2 / 2) := by
        refine intervalIntegral.integral_mono_on hR.le
          ((by fun_prop : Continuous fun r : ℝ =>
            r ^ (d - 1) - (1 / 2 : ℝ) * r ^ (d + 1)).intervalIntegrable 0 R)
          ((by fun_prop : Continuous fun r : ℝ =>
            r ^ (d - 1) * Real.exp (-r ^ 2 / 2)).intervalIntegrable 0 R)
          fun r hr => ?_
        have hx := exp_neg_ge_one_sub (r ^ 2 / 2)
        have hexp_eq : -(r ^ 2 / 2) = -r ^ 2 / 2 := by ring
        rw [hexp_eq] at hx
        have hmul := mul_le_mul_of_nonneg_left hx (pow_nonneg hr.1 (d - 1))
        have hp1 : r ^ (d - 1) * r ^ 2 = r ^ (d + 1) := by rw [← pow_add]; congr 1; omega
        calc r ^ (d - 1) - (1 / 2 : ℝ) * r ^ (d + 1)
            = r ^ (d - 1) - (1 / 2 : ℝ) * (r ^ (d - 1) * r ^ 2) := by rw [hp1]
          _ = r ^ (d - 1) * (1 - r ^ 2 / 2) := by ring
          _ ≤ r ^ (d - 1) * Real.exp (-r ^ 2 / 2) := hmul
      refine le_trans (le_of_eq ?_) hlin
      rw [intervalIntegral.integral_sub
            ((by fun_prop : Continuous fun r : ℝ => r ^ (d - 1)).intervalIntegrable 0 R)
            ((by fun_prop : Continuous fun r : ℝ => (1 / 2 : ℝ) * r ^ (d + 1)).intervalIntegrable 0 R),
        intervalIntegral.integral_const_mul, integral_pow, integral_pow,
        zero_pow (by omega), zero_pow (by omega), sub_zero, sub_zero]
      have hc0 : d - 1 + 1 = d := by omega
      have hcast0 : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hc0
      have hcast2 : ((d + 1 : ℕ) : ℝ) + 1 = (d : ℝ) + 2 := by push_cast; ring
      have hR2 : R ^ (d + 1 + 1) = R ^ d * R ^ 2 := by rw [← pow_add]
      rw [hc0, hcast0, hcast2, hR2]
      field_simp [hd_pos.ne', (by positivity : (0 : ℝ) < (d : ℝ) + 2).ne']
    have hden_fac_pos : 0 < 1 - (d : ℝ) / (2 * ((d : ℝ) + 2)) * R ^ 2 := by
      have h1 : (d : ℝ) / (2 * ((d : ℝ) + 2)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
      nlinarith [sq_nonneg R]
    have hden_fac_le1 : 1 - (d : ℝ) / (2 * ((d : ℝ) + 2)) * R ^ 2 ≤ 1 := by
      have : 0 ≤ (d : ℝ) / (2 * ((d : ℝ) + 2)) * R ^ 2 := by positivity
      linarith
    have hrec := refNormRadius_recursion hd hσ hρ hk
    have hI0_pos : 0 < ∫ r in (0 : ℝ)..R, r ^ (d - 1) * Real.exp (-r ^ 2 / 2) :=
      lt_of_lt_of_le (mul_pos (by positivity : 0 < R ^ d / (d : ℝ)) hden_fac_pos) hden_ge
    have hnum_nn : 0 ≤ ∫ r in (0 : ℝ)..R, r ^ (d - 1) * Real.exp (-(1 + snrRatio σ ρ) * r ^ 2 / 2) :=
      intervalIntegral.integral_nonneg hR.le fun r hr => by have hr0 : 0 ≤ r := hr.1; positivity
    have hquot_le :
        (∫ r in (0 : ℝ)..R, r ^ (d - 1) * Real.exp (-(1 + snrRatio σ ρ) * r ^ 2 / 2)) /
          (∫ r in (0 : ℝ)..R, r ^ (d - 1) * Real.exp (-r ^ 2 / 2)) ≤
        (1 - (1 + snrRatio σ ρ) * (d : ℝ) / (2 * ((d : ℝ) + 2)) * R ^ 2 +
          (1 + snrRatio σ ρ) ^ 2 * (d : ℝ) / (8 * ((d : ℝ) + 4)) * R ^ 4) /
        (1 - (d : ℝ) / (2 * ((d : ℝ) + 2)) * R ^ 2) := by
      have hdiv := div_le_div₀ (le_trans hnum_nn hnum_le) hnum_le
        (mul_pos (by positivity : 0 < R ^ d / (d : ℝ)) hden_fac_pos) hden_ge
      refine le_trans hdiv (le_of_eq ?_)
      have hRd_ne : R ^ d / (d : ℝ) ≠ 0 := (by positivity : 0 < R ^ d / (d : ℝ)).ne'
      field_simp [hRd_ne, hden_fac_pos.ne']
    have h1sub := exp_neg_ge_one_sub (snrRatio σ ρ / 2 * (refNormRadius d σ ρ (k + 1)) ^ 2)
    have hexp_eq : -(snrRatio σ ρ / 2 * (refNormRadius d σ ρ (k + 1)) ^ 2) =
        -(snrRatio σ ρ / 2) * (refNormRadius d σ ρ (k + 1)) ^ 2 := by ring
    rw [hexp_eq, hrec] at h1sub
    have hdiff : snrRatio σ ρ / 2 * (refNormRadius d σ ρ (k + 1)) ^ 2 ≥
        1 - (1 - (1 + snrRatio σ ρ) * (d : ℝ) / (2 * ((d : ℝ) + 2)) * R ^ 2 +
          (1 + snrRatio σ ρ) ^ 2 * (d : ℝ) / (8 * ((d : ℝ) + 4)) * R ^ 4) /
        (1 - (d : ℝ) / (2 * ((d : ℝ) + 2)) * R ^ 2) := by linarith
    have halg : 1 - (1 - (1 + snrRatio σ ρ) * (d : ℝ) / (2 * ((d : ℝ) + 2)) * R ^ 2 +
          (1 + snrRatio σ ρ) ^ 2 * (d : ℝ) / (8 * ((d : ℝ) + 4)) * R ^ 4) /
        (1 - (d : ℝ) / (2 * ((d : ℝ) + 2)) * R ^ 2) =
        (snrRatio σ ρ / 2 * (q * R ^ 2 * (1 - A * R ^ 2))) /
          (1 - (d : ℝ) / (2 * ((d : ℝ) + 2)) * R ^ 2) := by
      rw [eq_div_iff hden_fac_pos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hden_fac_pos.ne']
      dsimp only [q, A]
      have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
      have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
      field_simp [hlam.ne', hd2, hd4]
      ring
    rw [halg] at hdiff
    by_cases hneg : 1 - A * R ^ 2 ≤ 0
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg) (sq_nonneg _)
    · push Not at hneg
      have hge1 : snrRatio σ ρ / 2 * (q * R ^ 2 * (1 - A * R ^ 2)) ≤
          (snrRatio σ ρ / 2 * (q * R ^ 2 * (1 - A * R ^ 2))) /
            (1 - (d : ℝ) / (2 * ((d : ℝ) + 2)) * R ^ 2) := by
        rw [le_div_iff₀ hden_fac_pos]
        have hpos_num : 0 < snrRatio σ ρ / 2 * (q * R ^ 2 * (1 - A * R ^ 2)) := by positivity
        nlinarith
      nlinarith [half_pos hlam]
  -- Define b_k = q^{-k/2} R_k for k ≥ 1; b_k is strictly decreasing for k ≥ 1
  let b : ℕ → ℝ := fun k => (q ^ (-(k : ℝ) / 2)) * refNormRadius d σ ρ k
  have hb_pos : ∀ k : ℕ, 1 ≤ k → 0 < b k := fun k hk =>
    mul_pos (Real.rpow_pos_of_pos hq_pos _) (refNormRadius_pos hd hσ hρ hk)
  have hb_anti : ∀ k : ℕ, 1 ≤ k → b (k + 1) < b k := by
    intro k hk
    have hsq_lt := refNormRadius_succ_sq_lt hd hσ hρ hk
    have hsq_b : (b (k + 1)) ^ 2 < (b k) ^ 2 := by
      dsimp only [b]
      have hq2 : ∀ x : ℝ, (q ^ x) ^ 2 = q ^ (x * 2) := fun x => by
        rw [← Real.rpow_natCast (q ^ x) 2, ← Real.rpow_mul hq_pos.le]; simp
      rw [mul_pow, mul_pow, hq2, hq2]
      have e1 : -((k + 1 : ℕ) : ℝ) / 2 * 2 = -(k : ℝ) - 1 := by push_cast; ring
      have e2 : -(k : ℝ) / 2 * 2 = -(k : ℝ) := by ring
      rw [e1, e2, Real.rpow_sub hq_pos, Real.rpow_one]
      have hmul := mul_lt_mul_of_pos_left hsq_lt (Real.rpow_pos_of_pos hq_pos (-(k : ℝ)))
      have hrew : q ^ (-(k : ℝ)) / q * (refNormRadius d σ ρ (k + 1)) ^ 2 <
          q ^ (-(k : ℝ)) / q * (q * (refNormRadius d σ ρ k) ^ 2) :=
        mul_lt_mul_of_pos_left hsq_lt (div_pos (Real.rpow_pos_of_pos hq_pos _) hq_pos)
      have hcancel : q ^ (-(k : ℝ)) / q * (q * (refNormRadius d σ ρ k) ^ 2) =
          q ^ (-(k : ℝ)) * (refNormRadius d σ ρ k) ^ 2 := by field_simp [hq_pos.ne']
      linarith
    nlinarith [hb_pos k hk, hb_pos (k + 1) (by omega)]
  -- Since R_k² ≤ R_1² q^{k-1} → 0, pick k₀ ≥ 1 with R_k² ≤ 1 and A R_k² ≤ 1/2 for all k ≥ k₀
  have hR_tendsto0 : Tendsto (fun k : ℕ => (refNormRadius d σ ρ (k + 1)) ^ 2) atTop (nhds 0) := by
    refine squeeze_zero (fun k => sq_nonneg _) (fun k => refNormRadius_sq_le_geom hd hσ hρ k) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1).const_mul ((refNormRadius d σ ρ 1) ^ 2)
  have hev_small : ∀ᶠ n : ℕ in atTop,
      (refNormRadius d σ ρ (n + 1)) ^ 2 ≤ min 1 (1 / (2 * A)) :=
    hR_tendsto0 (Iic_mem_nhds (lt_min zero_lt_one (by positivity)))
  rcases Filter.eventually_atTop.mp hev_small with ⟨n₀, hn₀⟩
  set k₀ : ℕ := n₀ + 1
  have hk₀_small : ∀ j : ℕ, (refNormRadius d σ ρ (k₀ + j)) ^ 2 ≤ 1 ∧
      A * (refNormRadius d σ ρ (k₀ + j)) ^ 2 ≤ 1 / 2 := by
    intro j
    have h := hn₀ (n₀ + j) (by omega)
    have heq : n₀ + j + 1 = k₀ + j := by dsimp [k₀]; omega
    rw [heq] at h
    refine ⟨le_trans h (min_le_left _ _), ?_⟩
    have h2 : (refNormRadius d σ ρ (k₀ + j)) ^ 2 ≤ 1 / (2 * A) := le_trans h (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left h2 hA_pos.le
    have hcancel : A * (1 / (2 * A)) = 1 / 2 := by field_simp [hA_pos.ne']
    linarith
  -- Uniform positive lower bound on b(k₀ + m) for all m : ℕ via geometric tail sum
  have hsum_R : Summable fun j : ℕ => (refNormRadius d σ ρ (k₀ + j)) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_)
      ((summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left ((refNormRadius d σ ρ 1) ^ 2))
    have h := refNormRadius_sq_le_geom hd hσ hρ (n₀ + j)
    have hpow : q ^ (n₀ + j) ≤ q ^ j := by
      rw [pow_add]
      have hle1 : q ^ n₀ ≤ 1 := pow_le_one₀ hq_pos.le hq_lt1.le
      nlinarith [pow_nonneg hq_pos.le j]
    have heq : n₀ + j + 1 = k₀ + j := by dsimp [k₀]; omega
    rw [heq] at h
    exact le_trans h (mul_le_mul_of_nonneg_left hpow (sq_nonneg _))
  let S_tail : ℝ := ∑' j : ℕ, (refNormRadius d σ ρ (k₀ + j)) ^ 2
  have hb_lower : ∀ m : ℕ,
      b k₀ * Real.exp (-A * S_tail) ≤ b (k₀ + m) := by
    intro m
    have hlog_step : ∀ j : ℕ,
        -A * (refNormRadius d σ ρ (k₀ + j)) ^ 2 ≤ Real.log (b (k₀ + j + 1)) - Real.log (b (k₀ + j)) := by
      intro j
      have hlow := hR_lower (k₀ + j) (by omega) (hk₀_small j).1
      have hsq_ge : (b (k₀ + j)) ^ 2 * (1 - A * (refNormRadius d σ ρ (k₀ + j)) ^ 2) ≤
          (b (k₀ + j + 1)) ^ 2 := by
        dsimp only [b]
        have hq2 : ∀ x : ℝ, (q ^ x) ^ 2 = q ^ (x * 2) := fun x => by
          rw [← Real.rpow_natCast (q ^ x) 2, ← Real.rpow_mul hq_pos.le]; simp
        rw [mul_pow, mul_pow, hq2, hq2]
        have e1 : -((k₀ + j + 1 : ℕ) : ℝ) / 2 * 2 = -((k₀ + j : ℕ) : ℝ) - 1 := by push_cast; ring
        have e2 : -((k₀ + j : ℕ) : ℝ) / 2 * 2 = -((k₀ + j : ℕ) : ℝ) := by ring
        rw [e1, e2, Real.rpow_sub hq_pos, Real.rpow_one]
        have hmul := mul_le_mul_of_nonneg_left hlow
          (div_nonneg (Real.rpow_pos_of_pos hq_pos (-((k₀ + j : ℕ) : ℝ))).le hq_pos.le)
        have hcancel : q ^ (-((k₀ + j : ℕ) : ℝ)) / q *
            (q * (refNormRadius d σ ρ (k₀ + j)) ^ 2 * (1 - A * (refNormRadius d σ ρ (k₀ + j)) ^ 2)) =
            q ^ (-((k₀ + j : ℕ) : ℝ)) * (refNormRadius d σ ρ (k₀ + j)) ^ 2 *
              (1 - A * (refNormRadius d σ ρ (k₀ + j)) ^ 2) := by
          field_simp [hq_pos.ne']
        linarith
      have h1pos : 0 < 1 - A * (refNormRadius d σ ρ (k₀ + j)) ^ 2 := by linarith [(hk₀_small j).2]
      have hlog_sq := Real.log_le_log (mul_pos (sq_pos_of_pos (hb_pos (k₀ + j) (by omega))) h1pos) hsq_ge
      rw [Real.log_mul (sq_pos_of_pos (hb_pos (k₀ + j) (by omega))).ne' h1pos.ne',
        Real.log_pow, Real.log_pow] at hlog_sq
      have hlog1 := log_one_sub_ge_neg_two_mul (by positivity) (hk₀_small j).2
      push_cast at hlog_sq
      linarith
    have htele : ∑ j ∈ Finset.range m, (-A * (refNormRadius d σ ρ (k₀ + j)) ^ 2) ≤
        Real.log (b (k₀ + m)) - Real.log (b k₀) := by
      have hsum_le : ∑ j ∈ Finset.range m, (-A * (refNormRadius d σ ρ (k₀ + j)) ^ 2) ≤
          ∑ j ∈ Finset.range m, (Real.log (b (k₀ + j + 1)) - Real.log (b (k₀ + j))) :=
        Finset.sum_le_sum fun j _ => hlog_step j
      have htel : ∑ j ∈ Finset.range m, (Real.log (b (k₀ + j + 1)) - Real.log (b (k₀ + j))) =
          Real.log (b (k₀ + m)) - Real.log (b k₀) := by
        clear hsum_le
        induction m with
        | zero => simp
        | succ m' ihm =>
          rw [Finset.sum_range_succ, ihm]
          have hadd : k₀ + (m' + 1) = k₀ + m' + 1 := by omega
          rw [hadd]; ring
      rwa [htel] at hsum_le
    have hpart_le : ∑ j ∈ Finset.range m, (refNormRadius d σ ρ (k₀ + j)) ^ 2 ≤ S_tail :=
      hsum_R.sum_le_tsum (Finset.range m) (fun _ _ => sq_nonneg _)
    rw [← Finset.mul_sum] at htele
    have hlog_bound : Real.log (b k₀) + (-A * S_tail) ≤ Real.log (b (k₀ + m)) := by nlinarith
    have hexp := Real.exp_le_exp.mpr hlog_bound
    rw [Real.exp_add, Real.exp_log (hb_pos k₀ (by omega)), Real.exp_log (hb_pos (k₀ + m) (by omega))] at hexp
    exact hexp
  -- b(k₀ + m) is antitone and bounded below by b(k₀) exp(-A S_tail) > 0, hence converges to L_* > 0
  have hb_shift_anti : Antitone fun m : ℕ => b (k₀ + m) :=
    antitone_nat_of_succ_le fun m => (hb_anti (k₀ + m) (by omega)).le
  have hb_bdd : BddBelow (range fun m : ℕ => b (k₀ + m)) :=
    ⟨b k₀ * Real.exp (-A * S_tail), by rintro _ ⟨m, rfl⟩; exact hb_lower m⟩
  set Lstar : ℝ := ⨅ m : ℕ, b (k₀ + m)
  have hLstar_pos : 0 < Lstar := by
    have hpos : 0 < b k₀ * Real.exp (-A * S_tail) :=
      mul_pos (hb_pos k₀ (by omega)) (Real.exp_pos _)
    exact lt_of_lt_of_le hpos (le_ciInf hb_lower)
  have hb_tendsto_shift : Tendsto (fun m : ℕ => b (k₀ + m)) atTop (nhds Lstar) :=
    tendsto_atTop_ciInf hb_shift_anti hb_bdd
  have hb_tendsto : Tendsto b atTop (nhds Lstar) :=
    (tendsto_add_atTop_iff_nat k₀).mp (by simpa only [add_comm k₀] using hb_tendsto_shift)
  -- Connect e^{γ_d k} w_k to b_k^d / (2^{d/2} Γ(d/2 + 1)) via squeeze theorem
  set Cstar : ℝ := Lstar ^ d / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1))
  have hGpos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hCstar_pos : 0 < Cstar := by dsimp [Cstar]; positivity
  refine ⟨Cstar, hCstar_pos, ?_⟩
  have hpow_eq : ∀ k : ℕ, 1 ≤ k →
      Real.exp (gammaRate d * (k : ℝ)) * (refNormRadius d σ ρ k) ^ d = (b k) ^ d := by
    intro k hk
    dsimp only [b]
    rw [mul_pow, ← Real.rpow_natCast (q ^ (-(k : ℝ) / 2)) d, ← Real.rpow_mul hq_pos.le]
    congr 1
    have hexp_k : Real.exp (gammaRate d * (k : ℝ)) = (Real.exp (-gammaRate d)) ^ (-(k : ℝ)) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [hexp_k, exp_neg_gammaRate_eq hd, ← Real.rpow_mul hq_pos.le]
    congr 1; ring
  have ht_upper : Tendsto (fun k : ℕ => (b k) ^ d / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1)))
      atTop (nhds Cstar) := (hb_tendsto.pow d).div_const _
  have ht_exp : Tendsto (fun k : ℕ => Real.exp (-(refNormRadius d σ ρ k) ^ 2 / 2)) atTop (nhds 1) := by
    have h0 : Tendsto (fun k : ℕ => (refNormRadius d σ ρ k) ^ 2) atTop (nhds 0) :=
      (tendsto_add_atTop_iff_nat 1).mp hR_tendsto0
    have h0' : Tendsto (fun k : ℕ => -(refNormRadius d σ ρ k) ^ 2 / 2) atTop (nhds 0) := by
      simpa using (h0.neg).div_const 2
    have h1 := (Real.continuous_exp.tendsto 0).comp h0'
    simpa [Function.comp_def] using h1
  have ht_lower : Tendsto (fun k : ℕ => Real.exp (-(refNormRadius d σ ρ k) ^ 2 / 2) *
      ((b k) ^ d / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1)))) atTop (nhds Cstar) := by
    simpa [one_mul] using ht_exp.mul ht_upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lower ht_upper ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun k hk => ?_⟩
    have hge := refMass_ge_exp_volume hd hσ hρ hk
    have hmul := mul_le_mul_of_nonneg_left hge (Real.exp_pos (gammaRate d * (k : ℝ))).le
    have hrew : Real.exp (gammaRate d * (k : ℝ)) *
        (Real.exp (-(refNormRadius d σ ρ k) ^ 2 / 2) *
          ((refNormRadius d σ ρ k) ^ d / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1)))) =
        Real.exp (-(refNormRadius d σ ρ k) ^ 2 / 2) *
          ((Real.exp (gammaRate d * (k : ℝ)) * (refNormRadius d σ ρ k) ^ d) /
            (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1))) := by ring
    rw [hrew, hpow_eq k hk] at hmul
    exact hmul
  · refine Filter.eventually_atTop.mpr ⟨1, fun k hk => ?_⟩
    have hlt := (refMass_lt_volume hd hσ hρ hk).le
    have hmul := mul_le_mul_of_nonneg_left hlt (Real.exp_pos (gammaRate d * (k : ℝ))).le
    have hrew : Real.exp (gammaRate d * (k : ℝ)) *
        ((refNormRadius d σ ρ k) ^ d / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1))) =
        (Real.exp (gammaRate d * (k : ℝ)) * (refNormRadius d σ ρ k) ^ d) /
          (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1)) := by ring
    rw [hrew, hpow_eq k hk] at hmul
    exact hmul

/-- Scale invariance of centered normalized radii `R_k` and reference masses `w_k`:
equal variance ratio `λ = σ² / ρ²` yields identical `R_k` and `w_k` for all `k`. -/
lemma refNormRadius_and_refMass_scale_inv {d : ℕ} (hd : 1 ≤ d)
    {σ₁ ρ₁ σ₂ ρ₂ : ℝ} (hσ₁ : 0 < σ₁) (hρ₁ : 0 < ρ₁) (hσ₂ : 0 < σ₂) (hρ₂ : 0 < ρ₂)
    (hlam : snrRatio σ₁ ρ₁ = snrRatio σ₂ ρ₂) :
    (∀ k : ℕ, 1 ≤ k → refNormRadius d σ₁ ρ₁ k = refNormRadius d σ₂ ρ₂ k) ∧
    (∀ k : ℕ, refMass d σ₁ ρ₁ k = refMass d σ₂ ρ₂ k) := by
  have hR : ∀ k : ℕ, 1 ≤ k → refNormRadius d σ₁ ρ₁ k = refNormRadius d σ₂ ρ₂ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        have h1 := (refNormRadius_one_sq hd hσ₁ hρ₁).1
        have h2 := (refNormRadius_one_sq hd hσ₂ hρ₂).1
        have hp1 := refNormRadius_pos hd hσ₁ hρ₁ le_rfl
        have hp2 := refNormRadius_pos hd hσ₂ hρ₂ le_rfl
        rw [hlam] at h1
        nlinarith
      | succ n =>
        have hprev := ih (Nat.succ_pos n)
        have hrec1 := refNormRadius_recursion hd hσ₁ hρ₁ (Nat.succ_pos n)
        have hrec2 := refNormRadius_recursion hd hσ₂ hρ₂ (Nat.succ_pos n)
        rw [hlam, hprev] at hrec1
        have hexp := Real.exp_injective (hrec1.trans hrec2.symm)
        have hlam_pos : 0 < snrRatio σ₂ ρ₂ := snrRatio_pos hσ₂ hρ₂
        have hsq : (refNormRadius d σ₁ ρ₁ (n + 2)) ^ 2 = (refNormRadius d σ₂ ρ₂ (n + 2)) ^ 2 := by
          have hne : -(snrRatio σ₂ ρ₂ / 2) ≠ 0 := by linarith
          exact mul_left_cancel₀ hne hexp
        have hp1 := refNormRadius_pos hd hσ₁ hρ₁ (by omega : 1 ≤ n + 2)
        have hp2 := refNormRadius_pos hd hσ₂ hρ₂ (by omega : 1 ≤ n + 2)
        nlinarith
  refine ⟨hR, fun k => ?_⟩
  cases k with
  | zero => rw [refMass_zero d hσ₁ hρ₁, refMass_zero d hσ₂ hρ₂]
  | succ m =>
    rw [refMass_eq_integral hd hσ₁ hρ₁ (Nat.succ_pos m),
        refMass_eq_integral hd hσ₂ hρ₂ (Nat.succ_pos m),
        hR (m + 1) (Nat.succ_pos m)]

/-- **Theorem 2(1) (Packaged):** All 6 clauses of the first conjunct of `theorem_2_contraction_and_slope`. -/
theorem theorem_2_part1 {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    (∀ k : ℕ, 1 ≤ k →
      superlevelSet d σ ρ 0 (refLevel d σ ρ k) =
        closedBallE 0 (proposalStd σ ρ * refNormRadius d σ ρ k)) ∧
    (refNormRadius d σ ρ 1) ^ 2 = (d : ℝ) / snrRatio σ ρ * Real.log (1 + snrRatio σ ρ) ∧
    (refNormRadius d σ ρ 1) ^ 2 < (d : ℝ) ∧
    (∀ k : ℕ, 1 ≤ k →
      (refNormRadius d σ ρ (k + 1)) ^ 2 <
        ((d : ℝ) / ((d : ℝ) + 2)) * (refNormRadius d σ ρ k) ^ 2) ∧
    (∀ j : ℕ,
      refMass d σ ρ (j + 1) <
        ballConst d * (Real.log (1 + snrRatio σ ρ) / snrRatio σ ρ) ^ ((d : ℝ) / 2) *
          Real.exp (-gammaRate d * (j : ℝ)) ∧
      ballConst d * (Real.log (1 + snrRatio σ ρ) / snrRatio σ ρ) ^ ((d : ℝ) / 2) *
          Real.exp (-gammaRate d * (j : ℝ)) <
        ballConst d * Real.exp (-gammaRate d * (j : ℝ))) ∧
    ∃ Cstar : ℝ, 0 < Cstar ∧
      ∀ (σ' ρ' : ℝ), 0 < σ' → 0 < ρ' → snrRatio σ' ρ' = snrRatio σ ρ →
        Tendsto (fun k : ℕ => Real.exp (gammaRate d * (k : ℝ)) * refMass d σ' ρ' k)
          atTop (nhds Cstar) := by
  refine ⟨fun _ hk => refSuperlevel_eq_closedBallE hd hσ hρ hk,
    (refNormRadius_one_sq hd hσ hρ).1, (refNormRadius_one_sq hd hσ hρ).2,
    fun _ hk => refNormRadius_succ_sq_lt hd hσ hρ hk,
    fun j => refMass_exp_bound hd hσ hρ j, ?_⟩
  rcases refMass_asymptotic_limit hd hσ hρ with ⟨Cstar, hCpos, ht⟩
  refine ⟨Cstar, hCpos, fun σ' ρ' hσ' hρ' hlam => ?_⟩
  have hw := (refNormRadius_and_refMass_scale_inv hd hσ' hρ' hσ hρ hlam).2
  simpa [hw] using ht

end GaussianAGRS
