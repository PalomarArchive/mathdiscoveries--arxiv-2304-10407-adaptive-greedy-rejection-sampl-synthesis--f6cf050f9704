/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GaussianAGRS.SphericalMGF

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layer-Cake Representation, Strict Radial Monotonicity, and Valid Equal-Mass Bounds (Theorem 1(2)–(4))

Proves:
1. Superlevel-set/ball equivalences, `rearrangement` bijectivity, and `targetMeasure` radial mass.
2. Lemma 1.3: Layer-cake integral representation of `Q_μ(H_μ(L))` and `survivalAt d σ ρ μ L`.
3. Theorem 1(2): Centered strict monotonicity and strict radial monotonicity `u_k^{μ₂} < u_k^{μ₁} ≤ w_k`.
4. Continuity of `μ ↦ agrsLevel d σ ρ μ k` and `μ ↦ agrsSurvival d σ ρ μ (k + 1)` in all `d ≥ 1`.
5. Theorem 1(3): Explicit nested spherical equal-mass bounds `Bball`.
6. Theorem 1(4): Explicit 1D midpoint shifted-CDF equal-mass bounds `Bcdf`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set Filter

namespace GaussianAGRS

/-! ### Superlevel Sets, Ball Masses, and Rearrangement Properties -/

/-- Normalized shift norm `a(μ) = ‖μ‖ · s_P / σ² ≥ 0`. -/
noncomputable def normShift {d : ℕ} (σ ρ : ℝ) (μ : Fin d → ℝ) : ℝ :=
  Real.sqrt (normSq μ) * proposalStd σ ρ / σ ^ 2

lemma normShift_nonneg {d : ℕ} {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (μ : Fin d → ℝ) :
    0 ≤ normShift σ ρ μ := by
  unfold normShift
  have := proposalStd_pos hσ hρ
  positivity

lemma normShift_zero {d : ℕ} (σ ρ : ℝ) : normShift σ ρ (0 : Fin d → ℝ) = 0 := by
  simp [normShift, normSq]

lemma continuous_normShift (d : ℕ) (σ ρ : ℝ) : Continuous (normShift (d := d) σ ρ) := by
  unfold normShift normSq
  fun_prop

lemma densityRatio_eq_peak_mul_exp {d : ℕ} {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ x : Fin d → ℝ) :
    densityRatio σ ρ μ x =
      densityPeak d σ ρ μ *
        Real.exp (-(snrRatio σ ρ / 2) * (normSq (x - modeCenter σ ρ μ) / (proposalStd σ ρ) ^ 2)) := by
  unfold densityRatio snrRatio
  congr 2
  rw [proposalStd_sq hσ hρ]
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hρ2 : ρ ^ 2 ≠ 0 := (sq_pos_of_pos hρ).ne'
  have hv : σ ^ 2 + ρ ^ 2 ≠ 0 := by positivity
  field_simp [hσ2, hρ2, hv]

lemma superlevelSet_zero (d : ℕ) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (μ : Fin d → ℝ) :
    superlevelSet d σ ρ μ 0 = Set.univ := by
  ext x
  simp only [superlevelSet, Set.mem_ofPred_eq, mem_univ, iff_true]
  exact (densityRatio_pos hσ hρ μ x).le

/-- Normalized superlevel radius `R(L) = √((2 / λ) ln(r_μ^* / L))` for `L ∈ (0, r_μ^*]`. -/
noncomputable def superlevelRadius (d : ℕ) (σ ρ : ℝ) (μ : Fin d → ℝ) (L : ℝ) : ℝ :=
  Real.sqrt ((2 / snrRatio σ ρ) * Real.log (densityPeak d σ ρ μ / L))

lemma superlevelRadius_pos {d : ℕ} {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (μ : Fin d → ℝ)
    {L : ℝ} (hL0 : 0 < L) (hLpeak : L < densityPeak d σ ρ μ) :
    0 < superlevelRadius d σ ρ μ L := by
  unfold superlevelRadius
  have hlam : 0 < snrRatio σ ρ := snrRatio_pos hσ hρ
  have hlog : 0 < Real.log (densityPeak d σ ρ μ / L) :=
    Real.log_pos ((one_lt_div hL0).mpr hLpeak)
  exact Real.sqrt_pos.mpr (mul_pos (by positivity) hlog)

lemma superlevelSet_eq_closedBallE {d : ℕ} {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (μ : Fin d → ℝ)
    {L : ℝ} (hL0 : 0 < L) (hLpeak : L ≤ densityPeak d σ ρ μ) :
    superlevelSet d σ ρ μ L =
      closedBallE (modeCenter σ ρ μ) (proposalStd σ ρ * superlevelRadius d σ ρ μ L) := by
  have hsP : 0 < proposalStd σ ρ := proposalStd_pos hσ hρ
  have hlam : 0 < snrRatio σ ρ := snrRatio_pos hσ hρ
  have hrp : 0 < densityPeak d σ ρ μ := densityPeak_pos d hσ hρ μ
  have hlog_nn : 0 ≤ Real.log (densityPeak d σ ρ μ / L) :=
    Real.log_nonneg ((one_le_div hL0).mpr hLpeak)
  ext x
  simp only [superlevelSet, closedBallE, Set.mem_ofPred_eq, superlevelRadius]
  rw [densityRatio_eq_peak_mul_exp hσ hρ μ x, mul_pow,
    Real.sq_sqrt (mul_nonneg (by positivity) hlog_nn)]
  constructor
  · intro h
    have hexp_ge : L / densityPeak d σ ρ μ ≤
        Real.exp (-(snrRatio σ ρ / 2) * (normSq (x - modeCenter σ ρ μ) / (proposalStd σ ρ) ^ 2)) :=
      (div_le_iff₀ hrp).mpr (by linarith)
    have hlog_le := Real.log_le_log (div_pos hL0 hrp) hexp_ge
    rw [Real.log_exp] at hlog_le
    have hneg_log : Real.log (L / densityPeak d σ ρ μ) = -Real.log (densityPeak d σ ρ μ / L) := by
      rw [Real.log_div hL0.ne' hrp.ne', Real.log_div hrp.ne' hL0.ne']; ring
    rw [hneg_log] at hlog_le
    have h1 : (snrRatio σ ρ / 2) * (normSq (x - modeCenter σ ρ μ) / (proposalStd σ ρ) ^ 2) ≤
        Real.log (densityPeak d σ ρ μ / L) := by linarith
    have h2 : normSq (x - modeCenter σ ρ μ) / (proposalStd σ ρ) ^ 2 ≤
        (2 / snrRatio σ ρ) * Real.log (densityPeak d σ ρ μ / L) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / snrRatio σ ρ)
      have hsimp : (2 / snrRatio σ ρ) * ((snrRatio σ ρ / 2) *
          (normSq (x - modeCenter σ ρ μ) / (proposalStd σ ρ) ^ 2)) =
          normSq (x - modeCenter σ ρ μ) / (proposalStd σ ρ) ^ 2 := by
        field_simp [hlam.ne']
      rwa [hsimp] at this
    exact (div_le_iff₀ (sq_pos_of_pos hsP)).mp h2 |> fun h3 => by linarith
  · intro h
    have h2 : normSq (x - modeCenter σ ρ μ) / (proposalStd σ ρ) ^ 2 ≤
        (2 / snrRatio σ ρ) * Real.log (densityPeak d σ ρ μ / L) := by
      rw [div_le_iff₀ (sq_pos_of_pos hsP)]
      linarith
    have h1 : (snrRatio σ ρ / 2) * (normSq (x - modeCenter σ ρ μ) / (proposalStd σ ρ) ^ 2) ≤
        Real.log (densityPeak d σ ρ μ / L) := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ snrRatio σ ρ / 2)
      have hsimp : (snrRatio σ ρ / 2) * ((2 / snrRatio σ ρ) * Real.log (densityPeak d σ ρ μ / L)) =
          Real.log (densityPeak d σ ρ μ / L) := by field_simp [hlam.ne']
      rwa [hsimp] at this
    have hneg : -Real.log (densityPeak d σ ρ μ / L) ≤
        -(snrRatio σ ρ / 2) * (normSq (x - modeCenter σ ρ μ) / (proposalStd σ ρ) ^ 2) := by linarith
    have hexp := Real.exp_le_exp.mpr hneg
    rw [Real.exp_neg, Real.exp_log (div_pos hrp hL0), inv_div] at hexp
    have := mul_le_mul_of_nonneg_left hexp hrp.le
    have hmul : densityPeak d σ ρ μ * (L / densityPeak d σ ρ μ) = L := by field_simp [hrp.ne']
    linarith

lemma ballMass_eq_stdBallMass_normShift {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ}
    (hσ : 0 < σ) (hρ : 0 < ρ) (μ : Fin d → ℝ) {R : ℝ} (_hR : 0 ≤ R) :
    ballMass d σ ρ μ R = stdBallMass d (normShift σ ρ μ) R :=
  ballMass_eq_stdBallMass hd hσ hρ μ R

lemma radiusInv_eq_stdBallRadius_normShift {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ}
    (hσ : 0 < σ) (hρ : 0 < ρ) (μ : Fin d → ℝ) (u : ℝ) :
    radiusInv d σ ρ μ u = stdBallRadius d (normShift σ ρ μ) u :=
  radiusInv_eq_stdBallRadius hd hσ hρ μ u

lemma ballMass_zero {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (μ : Fin d → ℝ) :
    ballMass d σ ρ μ 0 = 0 := by
  rw [ballMass_eq_stdBallMass_normShift hd hσ hρ μ le_rfl, stdBallMass_zero hd]

lemma ballMass_strictMonoOn {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) : StrictMonoOn (ballMass d σ ρ μ) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [ballMass_eq_stdBallMass_normShift hd hσ hρ μ hr₁,
    ballMass_eq_stdBallMass_normShift hd hσ hρ μ hr₂]
  exact stdBallMass_strictMonoOn hd (normShift σ ρ μ) hr₁ hr₂ hlt

lemma ballMass_mem_Ioo {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {R : ℝ} (hR : 0 < R) : ballMass d σ ρ μ R ∈ Ioo (0 : ℝ) 1 := by
  rw [ballMass_eq_stdBallMass_normShift hd hσ hρ μ hR.le]
  exact stdBallMass_mem_Ioo hd (normShift σ ρ μ) hR

lemma ballMass_le_one (d : ℕ) {σ ρ : ℝ} (_hσ : 0 < σ) (_hρ : 0 < ρ) (μ : Fin d → ℝ) (R : ℝ) :
    ballMass d σ ρ μ R ≤ 1 := by
  unfold ballMass
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma ballMass_radiusInv {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ballMass d σ ρ μ (radiusInv d σ ρ μ u) = u := by
  rw [radiusInv_eq_stdBallRadius_normShift hd hσ hρ μ u]
  have hR : 0 < stdBallRadius d (normShift σ ρ μ) u := stdBallRadius_pos hd _ hu
  rw [ballMass_eq_stdBallMass_normShift hd hσ hρ μ hR.le, stdBallMass_stdBallRadius hd _ hu]

lemma radiusInv_ballMass {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    radiusInv d σ ρ μ (ballMass d σ ρ μ R) = R := by
  rw [radiusInv_eq_stdBallRadius_normShift hd hσ hρ μ,
    ballMass_eq_stdBallMass_normShift hd hσ hρ μ hR,
    stdBallRadius_stdBallMass hd _ hR]

lemma radiusInv_pos {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < radiusInv d σ ρ μ u := by
  rw [radiusInv_eq_stdBallRadius_normShift hd hσ hρ μ u]
  exact stdBallRadius_pos hd _ hu

lemma radiusInv_strictMonoOn {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) : StrictMonoOn (radiusInv d σ ρ μ) (Ioo (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  by_contra hge
  push Not at hge
  have hle := (ballMass_strictMonoOn hd hσ hρ μ).monotoneOn
    (radiusInv_pos hd hσ hρ μ hu₂).le (radiusInv_pos hd hσ hρ μ hu₁).le hge
  rw [ballMass_radiusInv hd hσ hρ μ hu₂, ballMass_radiusInv hd hσ hρ μ hu₁] at hle
  linarith

lemma rearrangement_mem_Ioo {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    rearrangement d σ ρ μ u ∈ Ioo 0 (densityPeak d σ ρ μ) := by
  unfold rearrangement
  have hrp : 0 < densityPeak d σ ρ μ := densityPeak_pos d hσ hρ μ
  have hlam : 0 < snrRatio σ ρ := snrRatio_pos hσ hρ
  have hR : 0 < radiusInv d σ ρ μ u := radiusInv_pos hd hσ hρ μ hu
  refine ⟨by positivity, ?_⟩
  have hexp : Real.exp (-(snrRatio σ ρ / 2) * (radiusInv d σ ρ μ u) ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hR])
  nlinarith

lemma rearrangement_strictAntiOn {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) : StrictAntiOn (rearrangement d σ ρ μ) (Ioo (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  unfold rearrangement
  have hrp : 0 < densityPeak d σ ρ μ := densityPeak_pos d hσ hρ μ
  have hlam : 0 < snrRatio σ ρ := snrRatio_pos hσ hρ
  have hR1 : 0 < radiusInv d σ ρ μ u₁ := radiusInv_pos hd hσ hρ μ hu₁
  have hRlt : radiusInv d σ ρ μ u₁ < radiusInv d σ ρ μ u₂ :=
    radiusInv_strictMonoOn hd hσ hρ μ hu₁ hu₂ hlt
  have hsq : (radiusInv d σ ρ μ u₁) ^ 2 < (radiusInv d σ ρ μ u₂) ^ 2 := by nlinarith
  have hexp : Real.exp (-(snrRatio σ ρ / 2) * (radiusInv d σ ρ μ u₂) ^ 2) <
      Real.exp (-(snrRatio σ ρ / 2) * (radiusInv d σ ρ μ u₁) ^ 2) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  exact mul_lt_mul_of_pos_left hexp hrp

lemma rearrangement_continuousOn {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) : ContinuousOn (rearrangement d σ ρ μ) (Ioo (0 : ℝ) 1) := by
  intro u hu
  have hrad : ContinuousAt (radiusInv d σ ρ μ) u := by
    have heq : radiusInv d σ ρ μ = stdBallRadius d (normShift σ ρ μ) :=
      funext (radiusInv_eq_stdBallRadius_normShift hd hσ hρ μ)
    rw [heq]
    exact (contDiffAt_stdBallRadius_oneVar hd (normShift σ ρ μ) hu).continuousAt
  have hc : ContinuousAt (rearrangement d σ ρ μ) u := by
    unfold rearrangement
    exact continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (hrad.pow 2)))
  exact hc.continuousWithinAt

lemma rearrangement_ballMass_superlevel {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {L : ℝ} (hL0 : 0 < L) (hLpeak : L < densityPeak d σ ρ μ) :
    rearrangement d σ ρ μ (ballMass d σ ρ μ (superlevelRadius d σ ρ μ L)) = L := by
  have hR : 0 < superlevelRadius d σ ρ μ L := superlevelRadius_pos hσ hρ μ hL0 hLpeak
  unfold rearrangement
  rw [radiusInv_ballMass hd hσ hρ μ hR.le]
  unfold superlevelRadius
  have hlam : 0 < snrRatio σ ρ := snrRatio_pos hσ hρ
  have hrp : 0 < densityPeak d σ ρ μ := densityPeak_pos d hσ hρ μ
  have hlog_nn : 0 ≤ Real.log (densityPeak d σ ρ μ / L) :=
    Real.log_nonneg ((one_le_div hL0).mpr hLpeak.le)
  rw [Real.sq_sqrt (mul_nonneg (by positivity) hlog_nn)]
  have hsimp : -(snrRatio σ ρ / 2) * ((2 / snrRatio σ ρ) * Real.log (densityPeak d σ ρ μ / L)) =
      -Real.log (densityPeak d σ ρ μ / L) := by field_simp [hlam.ne']
  rw [hsimp, Real.exp_neg, Real.exp_log (div_pos hrp hL0), inv_div]
  field_simp [hrp.ne']

lemma transferMap_rearrangement {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ₂ μ₁ : Fin d → ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    transferMap d σ ρ μ₂ μ₁ (rearrangement d σ ρ μ₁ u) = rearrangement d σ ρ μ₂ u := by
  unfold transferMap
  have hrp : 0 < densityPeak d σ ρ μ₁ := densityPeak_pos d hσ hρ μ₁
  have hlam : 0 < snrRatio σ ρ := snrRatio_pos hσ hρ
  have hR : 0 < radiusInv d σ ρ μ₁ u := radiusInv_pos hd hσ hρ μ₁ hu
  have hdiv : densityPeak d σ ρ μ₁ / rearrangement d σ ρ μ₁ u =
      Real.exp ((snrRatio σ ρ / 2) * (radiusInv d σ ρ μ₁ u) ^ 2) := by
    unfold rearrangement
    rw [div_mul_eq_div_div, div_self hrp.ne', one_div, ← Real.exp_neg]
    congr 1; ring
  rw [hdiv, Real.log_exp]
  have hsimp : (2 / snrRatio σ ρ) * ((snrRatio σ ρ / 2) * (radiusInv d σ ρ μ₁ u) ^ 2) =
      (radiusInv d σ ρ μ₁ u) ^ 2 := by field_simp [hlam.ne']
  rw [hsimp, Real.sqrt_sq hR.le, ballMass_radiusInv hd hσ hρ μ₁ hu]

lemma proposalMeasure_superlevelSet_eq_ballMass {d : ℕ} {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {L : ℝ} (hL0 : 0 < L) (hLpeak : L ≤ densityPeak d σ ρ μ) :
    (proposalMeasure d σ ρ (superlevelSet d σ ρ μ L)).toReal =
      ballMass d σ ρ μ (superlevelRadius d σ ρ μ L) := by
  rw [superlevelSet_eq_closedBallE hσ hρ μ hL0 hLpeak]
  rfl

/-- Exact target measure of a mode-centered closed ball in terms of `stdBallMass`. -/
theorem targetMeasure_closedBallE_eq_stdBallMass {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ}
    (hσ : 0 < σ) (hρ : 0 < ρ) (μ : Fin d → ℝ) {R : ℝ} (_hR : 0 ≤ R) :
    (targetMeasure d μ ρ (closedBallE (modeCenter σ ρ μ) (proposalStd σ ρ * R))).toReal =
      stdBallMass d (normShift σ ρ μ / Real.sqrt (1 + snrRatio σ ρ))
        (Real.sqrt (1 + snrRatio σ ρ) * R) := by
  have hsP : 0 < proposalStd σ ρ := proposalStd_pos hσ hρ
  have hlam : 0 < snrRatio σ ρ := snrRatio_pos hσ hρ
  have h1lam : 0 < Real.sqrt (1 + snrRatio σ ρ) := Real.sqrt_pos.mpr (by positivity)
  have hratio : proposalStd σ ρ / ρ = Real.sqrt (1 + snrRatio σ ρ) := by
    calc proposalStd σ ρ / ρ
        = Real.sqrt (σ ^ 2 + ρ ^ 2) / Real.sqrt (ρ ^ 2) := by
            rw [proposalStd, Real.sqrt_sq hρ.le]
      _ = Real.sqrt ((σ ^ 2 + ρ ^ 2) / ρ ^ 2) := (Real.sqrt_div (by positivity) _).symm
      _ = Real.sqrt (1 + snrRatio σ ρ) := by
            rw [snrRatio, add_div, div_self (sq_pos_of_pos hρ).ne', add_comm]
  let T : (Fin d → ℝ) → (Fin d → ℝ) := fun x i => (x i - μ i) / ρ
  have hT_meas : Measurable T := by unfold T; fun_prop
  have hmap : (targetMeasure d μ ρ).map T = stdGauss d := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hT_meas (MeasurableSet.univ_pi hs)]
    have hpre : T ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => (fun t : ℝ => (t - μ i) / ρ) ⁻¹' s i := by
      ext x; simp [T]
    rw [hpre, targetMeasure_eq_pi, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : (gaussianReal (μ i) (targetVar ρ)).map (fun t : ℝ => (t - μ i) / ρ) =
        gaussianReal 0 1 := by
      have hsub : (fun t : ℝ => (t - μ i) / ρ) =
          (fun s : ℝ => s / ρ) ∘ (fun t : ℝ => t - μ i) := rfl
      rw [hsub, ← Measure.map_map (by fun_prop) (by fun_prop)]
      have hshift : (gaussianReal (μ i) (targetVar ρ)).map (fun t : ℝ => t - μ i) =
          gaussianReal 0 (targetVar ρ) := by
        have h := gaussianReal_map_add_const (μ := μ i) (v := targetVar ρ) (-μ i)
        simpa [sub_eq_add_neg] using h
      rw [hshift, gaussianReal_map_div_const, zero_div]
      congr 1
      apply Subtype.ext
      change ρ ^ 2 / ρ ^ 2 = 1
      exact div_self (sq_pos_of_pos hρ).ne'
    rw [← h1, Measure.map_apply (by fun_prop) (hs i)]
  let c : Fin d → ℝ := fun i => (ρ / σ ^ 2) * μ i
  have hpre : closedBallE (modeCenter σ ρ μ) (proposalStd σ ρ * R) =
      T ⁻¹' closedBallE c (Real.sqrt (1 + snrRatio σ ρ) * R) := by
    ext x
    simp only [closedBallE, Set.mem_ofPred_eq, mem_preimage, T, c, normSq, Pi.sub_apply,
      modeCenter]
    have hcoord : ∀ i : Fin d,
        ((x i - μ i) / ρ - (ρ / σ ^ 2) * μ i) ^ 2 =
          (x i - (σ ^ 2 + ρ ^ 2) / σ ^ 2 * μ i) ^ 2 / ρ ^ 2 := by
      intro i
      have h1 : (x i - μ i) / ρ - (ρ / σ ^ 2) * μ i =
          (x i - (σ ^ 2 + ρ ^ 2) / σ ^ 2 * μ i) / ρ := by
        field_simp [hρ.ne', (sq_pos_of_pos hσ).ne']
        ring
      rw [h1, div_pow]
    simp_rw [hcoord, ← Finset.sum_div, ← hratio, div_mul_eq_mul_div, div_pow]
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hρ)).symm
  have hmeas_ball : MeasurableSet (closedBallE c (Real.sqrt (1 + snrRatio σ ρ) * R)) :=
    (isClosed_le (by unfold normSq; fun_prop) continuous_const).measurableSet
  rw [hpre, ← Measure.map_apply hT_meas hmeas_ball, hmap,
    stdGauss_closedBallE_eq_stdBallMass hd c (Real.sqrt (1 + snrRatio σ ρ) * R)]
  congr 1
  have hnorm_c : Real.sqrt (normSq c) = normShift σ ρ μ / Real.sqrt (1 + snrRatio σ ρ) := by
    have hsq_c : normSq c = (ρ / σ ^ 2) ^ 2 * normSq μ := by
      unfold normSq c
      simp_rw [mul_pow, ← Finset.mul_sum]
    rw [hsq_c, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), ← hratio]
    unfold normShift
    field_simp [hsP.ne', hρ.ne', (sq_pos_of_pos hσ).ne']
  rw [hnorm_c]

/-! ### Lemma 1.3: Layer-Cake Representation of Superlevel Sets -/

/-- Under `P = N(0, (σ² + ρ²) I_d)`, the radial CDF `U(x) = u_μ(‖x - ν‖ / s_P)` is `Unif(0, 1)`. -/
lemma proposalMeasure_map_radialCDF_eq_uniform {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ}
    (hσ : 0 < σ) (hρ : 0 < ρ) (μ : Fin d → ℝ) :
    (proposalMeasure d σ ρ).map
        (fun x => ballMass d σ ρ μ (Real.sqrt (normSq (x - modeCenter σ ρ μ)) / proposalStd σ ρ)) =
      volume.restrict (Ioo (0 : ℝ) 1) := by
  have hsP : 0 < proposalStd σ ρ := proposalStd_pos hσ hρ
  let U : (Fin d → ℝ) → ℝ :=
    fun x => ballMass d σ ρ μ (Real.sqrt (normSq (x - modeCenter σ ρ μ)) / proposalStd σ ρ)
  have hU_cont : Continuous U := by
    have hbm_cont : Continuous (fun r : ℝ => stdBallMassSmooth d (normShift σ ρ μ, r)) :=
      (contDiff_stdBallMassSmooth hd).continuous.comp (continuous_const.prodMk continuous_id)
    have hU_eq : U = fun x =>
        stdBallMassSmooth d (normShift σ ρ μ, Real.sqrt (normSq (x - modeCenter σ ρ μ)) / proposalStd σ ρ) := by
      ext x; dsimp only [U]
      exact (ballMass_eq_stdBallMass_normShift hd hσ hρ μ (by positivity)).trans
        (stdBallMass_eq_smooth hd _ (by positivity))
    rw [hU_eq]
    exact hbm_cont.comp (by unfold normSq; fun_prop)
  have hU_meas : Measurable U := hU_cont.measurable
  have : IsProbabilityMeasure ((proposalMeasure d σ ρ).map U) :=
    ⟨by rw [Measure.map_apply hU_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_Iic _ _ fun u => ?_
  rw [Measure.map_apply hU_meas measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  by_cases hu0 : u ≤ 0
  · have hinter : Iic u ∩ Ioo (0 : ℝ) 1 = ∅ := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]
      intro ⟨h1, h2, _⟩; linarith
    rw [hinter, measure_empty]
    have hsub : U ⁻¹' Iic u ⊆ closedBallE (modeCenter σ ρ μ) (proposalStd σ ρ * 0) := by
      intro x hx
      simp only [mem_preimage, mem_Iic] at hx
      simp only [closedBallE, Set.mem_ofPred_eq, mul_zero, sq]
      by_contra hpos
      push Not at hpos
      have hrpos : 0 < Real.sqrt (normSq (x - modeCenter σ ρ μ)) / proposalStd σ ρ :=
        div_pos (Real.sqrt_pos.mpr hpos) hsP
      have hUpos : 0 < U x := (ballMass_mem_Ioo hd hσ hρ μ hrpos).1
      linarith
    have hzero_ball : proposalMeasure d σ ρ (closedBallE (modeCenter σ ρ μ) (proposalStd σ ρ * 0)) = 0 := by
      have h0 : (proposalMeasure d σ ρ (closedBallE (modeCenter σ ρ μ) (proposalStd σ ρ * 0))).toReal = 0 :=
        ballMass_zero hd hσ hρ μ
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
    exact measure_mono_null hsub hzero_ball
  · push Not at hu0
    by_cases hu1 : 1 ≤ u
    · have hinter : Iic u ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
        ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioo, and_iff_right_iff_imp]
        intro ⟨_, h2⟩; linarith
      rw [hinter, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
      have huniv : U ⁻¹' Iic u = Set.univ := by
        ext x; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        exact le_trans (ballMass_le_one d hσ hρ μ _) hu1
      rw [huniv, measure_univ]
    · push Not at hu1
      have hu_ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0, hu1⟩
      have hinter : Iic u ∩ Ioo (0 : ℝ) 1 = Ioc (0 : ℝ) u := by
        ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, lt_of_le_of_lt h2 hu1⟩
      rw [hinter, Real.volume_Ioc, sub_zero]
      have hpre : U ⁻¹' Iic u =
          closedBallE (modeCenter σ ρ μ) (proposalStd σ ρ * radiusInv d σ ρ μ u) := by
        have hRpos : 0 < radiusInv d σ ρ μ u := radiusInv_pos hd hσ hρ μ hu_ioo
        ext x
        simp only [mem_preimage, mem_Iic, closedBallE, Set.mem_ofPred_eq]
        have hbm := ballMass_radiusInv hd hσ hρ μ hu_ioo
        have hmono := ballMass_strictMonoOn hd hσ hρ μ
        have hr_nn : 0 ≤ Real.sqrt (normSq (x - modeCenter σ ρ μ)) / proposalStd σ ρ := by positivity
        have hiff1 : U x ≤ u ↔
            Real.sqrt (normSq (x - modeCenter σ ρ μ)) / proposalStd σ ρ ≤ radiusInv d σ ρ μ u := by
          calc U x ≤ u
              ↔ ballMass d σ ρ μ (Real.sqrt (normSq (x - modeCenter σ ρ μ)) / proposalStd σ ρ) ≤
                  ballMass d σ ρ μ (radiusInv d σ ρ μ u) := by rw [hbm]
            _ ↔ Real.sqrt (normSq (x - modeCenter σ ρ μ)) / proposalStd σ ρ ≤
                  radiusInv d σ ρ μ u := hmono.le_iff_le hr_nn hRpos.le
        rw [hiff1, div_le_iff₀ hsP]
        have hnn : 0 ≤ normSq (x - modeCenter σ ρ μ) := normSq_nonneg _
        constructor
        · intro h
          have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) h
          rw [Real.mul_self_sqrt hnn] at hsq
          nlinarith
        · intro h
          have hsq' : normSq (x - modeCenter σ ρ μ) ≤ (radiusInv d σ ρ μ u * proposalStd σ ρ) ^ 2 := by
            nlinarith
          calc Real.sqrt (normSq (x - modeCenter σ ρ μ))
              ≤ Real.sqrt ((radiusInv d σ ρ μ u * proposalStd σ ρ) ^ 2) := Real.sqrt_le_sqrt hsq'
            _ = radiusInv d σ ρ μ u * proposalStd σ ρ :=
                Real.sqrt_sq (mul_nonneg hRpos.le hsP.le)
      rw [hpre]
      have hbm := ballMass_radiusInv hd hσ hρ μ hu_ioo
      unfold ballMass at hbm
      conv_rhs => rw [← hbm]
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma integrableOn_rearrangement {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) :
    IntegrableOn (rearrangement d σ ρ μ) (Ioo (0 : ℝ) 1) := by
  have hmeas : AEStronglyMeasurable (rearrangement d σ ρ μ) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (rearrangement_continuousOn hd hσ hρ μ).aestronglyMeasurable measurableSet_Ioo
  refine Integrable.of_bound hmeas (densityPeak d σ ρ μ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hm := rearrangement_mem_Ioo hd hσ hρ μ hs
  rw [Real.norm_eq_abs, abs_of_pos hm.1]
  exact hm.2.le

/-- **Lemma 1.3 (Layer-Cake Representation of Superlevel Sets):**
For every `L ∈ [0, r_μ^*)`, letting `u = P(H_μ(L)) ∈ (0, 1]`,
`Q_μ(H_μ(L)) = ∫_{0}^{u} r_μ^↓(s) ds` and `S = Q_μ(H_μ(L)) - L · P(H_μ(L)) = ∫_{0}^{u} (r_μ^↓(s) - L) ds > 0`. -/
theorem layerCake_superlevel {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {L : ℝ} (hL0 : 0 ≤ L) (hLpeak : L < densityPeak d σ ρ μ) :
    let u := (proposalMeasure d σ ρ (superlevelSet d σ ρ μ L)).toReal
    u ∈ Ioc (0 : ℝ) 1 ∧
    (targetMeasure d μ ρ (superlevelSet d σ ρ μ L)).toReal =
      ∫ s in Ioo (0 : ℝ) u, rearrangement d σ ρ μ s ∧
    survivalAt d σ ρ μ L =
      ∫ s in Ioo (0 : ℝ) u, (rearrangement d σ ρ μ s - L) ∧
    0 < survivalAt d σ ρ μ L := by
  have hsP : 0 < proposalStd σ ρ := proposalStd_pos hσ hρ
  set u : ℝ := (proposalMeasure d σ ρ (superlevelSet d σ ρ μ L)).toReal
  let U : (Fin d → ℝ) → ℝ :=
    fun x => ballMass d σ ρ μ (Real.sqrt (normSq (x - modeCenter σ ρ μ)) / proposalStd σ ρ)
  have hU_cont : Continuous U := by
    have hbm_cont : Continuous (fun r : ℝ => stdBallMassSmooth d (normShift σ ρ μ, r)) :=
      (contDiff_stdBallMassSmooth hd).continuous.comp (continuous_const.prodMk continuous_id)
    have hU_eq : U = fun x =>
        stdBallMassSmooth d (normShift σ ρ μ, Real.sqrt (normSq (x - modeCenter σ ρ μ)) / proposalStd σ ρ) := by
      ext x; dsimp only [U]
      exact (ballMass_eq_stdBallMass_normShift hd hσ hρ μ (by positivity)).trans
        (stdBallMass_eq_smooth hd _ (by positivity))
    rw [hU_eq]; exact hbm_cont.comp (by unfold normSq; fun_prop)
  have hU_meas : Measurable U := hU_cont.measurable
  have hU_law := proposalMeasure_map_radialCDF_eq_uniform hd hσ hρ μ
  have hu_mem : u ∈ Ioc (0 : ℝ) 1 := by
    by_cases hLz : L = 0
    · subst hLz
      have hu1 : u = 1 := by
        dsimp only [u]; rw [superlevelSet_zero d hσ hρ μ, measure_univ, ENNReal.toReal_one]
      rw [hu1]; exact ⟨zero_lt_one, le_rfl⟩
    · have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hLz)
      have hu_eq : u = ballMass d σ ρ μ (superlevelRadius d σ ρ μ L) :=
        proposalMeasure_superlevelSet_eq_ballMass hσ hρ μ hLpos hLpeak.le
      have hioo := ballMass_mem_Ioo hd hσ hρ μ (superlevelRadius_pos hσ hρ μ hLpos hLpeak)
      rw [hu_eq]; exact ⟨hioo.1, hioo.2.le⟩
  have hr_eq : ∀ x : Fin d → ℝ, densityRatio σ ρ μ x = rearrangement d σ ρ μ (U x) := by
    intro x
    unfold rearrangement; dsimp only [U]
    have hr_nn : 0 ≤ Real.sqrt (normSq (x - modeCenter σ ρ μ)) / proposalStd σ ρ := by positivity
    rw [radiusInv_ballMass hd hσ hρ μ hr_nn, div_pow, Real.sq_sqrt (normSq_nonneg _)]
    exact densityRatio_eq_peak_mul_exp hσ hρ μ x
  have hU_pos_ae : ∀ᵐ x ∂(proposalMeasure d σ ρ), 0 < U x ∧ U x < 1 := by
    have h0 : (proposalMeasure d σ ρ) (U ⁻¹' (Ioo (0 : ℝ) 1)ᶜ) = 0 := by
      rw [← Measure.map_apply hU_meas measurableSet_Ioo.compl, hU_law,
        Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
    rw [ae_iff]
    exact measure_mono_null (fun x hx => by simpa [mem_Ioo] using hx) h0
  have hU_ne_u_ae : ∀ᵐ x ∂(proposalMeasure d σ ρ), U x ≠ u := by
    have h0 : (proposalMeasure d σ ρ) (U ⁻¹' {u}) = 0 := by
      rw [← Measure.map_apply hU_meas (measurableSet_singleton u), hU_law,
        Measure.restrict_apply (measurableSet_singleton u)]
      exact measure_mono_null Set.inter_subset_left (by simp)
    rw [ae_iff]
    exact measure_mono_null (fun x hx => by simpa using hx) h0
  have hset_ae : (superlevelSet d σ ρ μ L : Set (Fin d → ℝ)) =ᵐ[proposalMeasure d σ ρ]
      U ⁻¹' Ioo (0 : ℝ) u := by
    filter_upwards [hU_pos_ae, hU_ne_u_ae] with x ⟨hx0, hx1⟩ hne
    simp only [eq_iff_iff, mem_preimage, mem_Ioo]
    by_cases hLz : L = 0
    · subst hLz
      have hu1 : u = 1 := by
        dsimp only [u]; rw [superlevelSet_zero d hσ hρ μ, measure_univ, ENNReal.toReal_one]
      rw [superlevelSet_zero d hσ hρ μ, hu1]
      simp [hx0, hx1]
    · have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hLz)
      have hu_eq : u = ballMass d σ ρ μ (superlevelRadius d σ ρ μ L) :=
        proposalMeasure_superlevelSet_eq_ballMass hσ hρ μ hLpos hLpeak.le
      have hu_ioo : u ∈ Ioo (0 : ℝ) 1 := by
        rw [hu_eq]; exact ballMass_mem_Ioo hd hσ hρ μ (superlevelRadius_pos hσ hρ μ hLpos hLpeak)
      have hrearr_u : rearrangement d σ ρ μ u = L := by
        rw [hu_eq]; exact rearrangement_ballMass_superlevel hd hσ hρ μ hLpos hLpeak
      simp only [superlevelSet, Set.mem_ofPred_eq, hr_eq x, ← hrearr_u]
      have hanti := rearrangement_strictAntiOn hd hσ hρ μ
      constructor
      · intro hge
        refine ⟨hx0, ?_⟩
        by_contra hnot
        push Not at hnot
        have hgt : u < U x := lt_of_le_of_ne hnot hne.symm
        exact not_lt_of_ge hge (hanti hu_ioo ⟨hx0, hx1⟩ hgt)
      · rintro ⟨_, hlt⟩
        exact (hanti ⟨hx0, hx1⟩ hu_ioo hlt).le
  have hsuper_meas : MeasurableSet (superlevelSet d σ ρ μ L) :=
    (isClosed_le continuous_const (by unfold densityRatio normSq; fun_prop)).measurableSet
  have hint_u : IntegrableOn (rearrangement d σ ρ μ) (Ioo (0 : ℝ) u) :=
    (integrableOn_rearrangement hd hσ hρ μ).mono_set (Ioo_subset_Ioo_right hu_mem.2)
  have hQ_eq : (targetMeasure d μ ρ (superlevelSet d σ ρ μ L)).toReal =
      ∫ s in Ioo (0 : ℝ) u, rearrangement d σ ρ μ s := by
    rw [targetMeasure_eq_withDensity_proposalMeasure d hσ hρ μ, withDensity_apply _ hsuper_meas,
      setLIntegral_congr hset_ae]
    simp_rw [hr_eq]
    have hrearr_aem : AEMeasurable (fun s => ENNReal.ofReal (rearrangement d σ ρ μ s))
        ((proposalMeasure d σ ρ).map U) := by
      rw [hU_law]
      exact (rearrangement_continuousOn hd hσ hρ μ).aestronglyMeasurable
        measurableSet_Ioo |>.aemeasurable.ennreal_ofReal
    have hmap_int : ∫⁻ x in U ⁻¹' Ioo (0 : ℝ) u, ENNReal.ofReal (rearrangement d σ ρ μ (U x))
        ∂(proposalMeasure d σ ρ) =
        ∫⁻ s in Ioo (0 : ℝ) u, ENNReal.ofReal (rearrangement d σ ρ μ s)
          ∂((proposalMeasure d σ ρ).map U) := by
      rw [← lintegral_indicator (measurableSet_Ioo.preimage hU_meas),
        ← lintegral_indicator measurableSet_Ioo]
      have hind : (U ⁻¹' Ioo (0 : ℝ) u).indicator
          (fun x => ENNReal.ofReal (rearrangement d σ ρ μ (U x))) =
          fun x => (Ioo (0 : ℝ) u).indicator
            (fun s => ENNReal.ofReal (rearrangement d σ ρ μ s)) (U x) := by
        ext x; by_cases hx : U x ∈ Ioo (0 : ℝ) u <;> simp [hx]
      rw [hind]
      exact (lintegral_map' (hrearr_aem.indicator measurableSet_Ioo) hU_meas.aemeasurable).symm
    rw [hmap_int, hU_law, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_right hu_mem.2),
      ← ofReal_integral_eq_lintegral_ofReal hint_u
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
          (rearrangement_mem_Ioo hd hσ hρ μ ⟨hs.1, lt_of_lt_of_le hs.2 hu_mem.2⟩).1.le),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun s hs =>
        (rearrangement_mem_Ioo hd hσ hρ μ ⟨hs.1, lt_of_lt_of_le hs.2 hu_mem.2⟩).1.le)]
  have hS_eq : survivalAt d σ ρ μ L = ∫ s in Ioo (0 : ℝ) u, (rearrangement d σ ρ μ s - L) := by
    unfold survivalAt
    change (targetMeasure d μ ρ (superlevelSet d σ ρ μ L)).toReal - L * u = _
    rw [hQ_eq, integral_sub hint_u (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)),
      setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hu_mem.1.le, smul_eq_mul, mul_comm]
  have hS_pos : 0 < survivalAt d σ ρ μ L := by
    rw [hS_eq]
    have hgt : ∀ s ∈ Ioo (0 : ℝ) u, L < rearrangement d σ ρ μ s := by
      intro s hs
      have hs_ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_lt_of_le hs.2 hu_mem.2⟩
      by_cases hLz : L = 0
      · subst hLz; exact (rearrangement_mem_Ioo hd hσ hρ μ hs_ioo).1
      · have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hLz)
        have hu_eq : u = ballMass d σ ρ μ (superlevelRadius d σ ρ μ L) :=
          proposalMeasure_superlevelSet_eq_ballMass hσ hρ μ hLpos hLpeak.le
        have hu_ioo : u ∈ Ioo (0 : ℝ) 1 := by
          rw [hu_eq]; exact ballMass_mem_Ioo hd hσ hρ μ (superlevelRadius_pos hσ hρ μ hLpos hLpeak)
        have hrearr_u : rearrangement d σ ρ μ u = L := by
          rw [hu_eq]; exact rearrangement_ballMass_superlevel hd hσ hρ μ hLpos hLpeak
        rw [← hrearr_u]
        exact rearrangement_strictAntiOn hd hσ hρ μ hs_ioo hu_ioo hs.2
    -- Lower bound on the subinterval [u / 4, u / 2] ⊂ (0, u)
    have hsub : Icc (u / 4) (u / 2) ⊆ Ioo (0 : ℝ) u := fun s hs =>
      ⟨by linarith [hs.1, hu_mem.1], by linarith [hs.2, hu_mem.1]⟩
    have hval_pos : 0 < rearrangement d σ ρ μ (u / 2) - L :=
      sub_pos.mpr (hgt (u / 2) ⟨by linarith [hu_mem.1], by linarith [hu_mem.1]⟩)
    have hle_sub : ∀ s ∈ Icc (u / 4) (u / 2),
        rearrangement d σ ρ μ (u / 2) - L ≤ rearrangement d σ ρ μ s - L := by
      intro s hs
      have hanti := (rearrangement_strictAntiOn hd hσ hρ μ).antitoneOn
        ⟨(hsub hs).1, lt_of_lt_of_le (hsub hs).2 hu_mem.2⟩
        ⟨by linarith [hu_mem.1], lt_of_lt_of_le (by linarith [hu_mem.1]) hu_mem.2⟩ hs.2
      linarith
    have hsub_int : ∫ s in Icc (u / 4) (u / 2), (rearrangement d σ ρ μ s - L) ≤
        ∫ s in Ioo (0 : ℝ) u, (rearrangement d σ ρ μ s - L) :=
      setIntegral_mono_set
        (hint_u.sub (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => (sub_pos.mpr (hgt s hs)).le)
        (Eventually.of_forall hsub)
    have hconst_le : ∫ _s in Icc (u / 4) (u / 2), (rearrangement d σ ρ μ (u / 2) - L) ≤
        ∫ s in Icc (u / 4) (u / 2), (rearrangement d σ ρ μ s - L) :=
      setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        ((hint_u.sub (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))).mono_set hsub)
        measurableSet_Icc hle_sub
    have hconst_val : ∫ _s in Icc (u / 4) (u / 2), (rearrangement d σ ρ μ (u / 2) - L) =
        (u / 4) * (rearrangement d σ ρ μ (u / 2) - L) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc,
        show u / 2 - u / 4 = u / 4 by ring, ENNReal.toReal_ofReal (by linarith [hu_mem.1]),
        smul_eq_mul]
    have hpos_prod : 0 < (u / 4) * (rearrangement d σ ρ μ (u / 2) - L) :=
      mul_pos (by linarith [hu_mem.1]) hval_pos
    linarith
  exact ⟨hu_mem, hQ_eq, hS_eq, hS_pos⟩

/-! ### Theorem 1(2): Centered Strict Monotonicity and Strict Radial Monotonicity -/

lemma refLevel_eq_agrsLevel_zero (d : ℕ) (σ ρ : ℝ) (k : ℕ) :
    refLevel d σ ρ k = agrsLevel d σ ρ 0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [refLevel, agrsLevel, refMass, ih]

lemma strictConvex_tangent_lt {ψ : ℝ → ℝ} {r : ℝ}
    (hcd : ContDiffOn ℝ ⊤ ψ (Ioo 0 r))
    (h2 : ∀ x ∈ Ioo 0 r, 0 < deriv (deriv ψ) x)
    {m₀ y : ℝ} (hm₀ : m₀ ∈ Ioo 0 r) (hy : y ∈ Ioo 0 r) (hne : y ≠ m₀) :
    ψ m₀ + deriv ψ m₀ * (y - m₀) < ψ y := by
  have hd_mono : StrictMonoOn (deriv ψ) (Ioo 0 r) := by
    have hcd1 : ContDiffOn ℝ ⊤ (deriv ψ) (Ioo 0 r) :=
      hcd.deriv_of_isOpen isOpen_Ioo le_top
    exact strictMonoOn_of_deriv_pos (convex_Ioo 0 r) hcd1.continuousOn fun x hx =>
      h2 x (interior_subset hx)
  have hdiff : ∀ x ∈ Ioo 0 r, HasDerivAt ψ (deriv ψ x) x := fun x hx =>
    ((hcd.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ (deriv ψ) hlt
      (hcd.continuousOn.mono fun t ht => ⟨lt_of_lt_of_le hy.1 ht.1, lt_of_le_of_lt ht.2 hm₀.2⟩)
      (fun t ht => hdiff t ⟨lt_trans hy.1 ht.1, lt_trans ht.2 hm₀.2⟩)
    have hcm : deriv ψ c < deriv ψ m₀ :=
      hd_mono ⟨lt_trans hy.1 hc.1, lt_trans hc.2 hm₀.2⟩ hm₀ hc.2
    have hsub : m₀ - y > 0 := sub_pos.mpr hlt
    have heq : ψ m₀ - ψ y = deriv ψ c * (m₀ - y) := by
      rw [hslope, div_mul_cancel₀ _ hsub.ne']
    nlinarith
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ (deriv ψ) hgt
      (hcd.continuousOn.mono fun t ht => ⟨lt_of_lt_of_le hm₀.1 ht.1, lt_of_le_of_lt ht.2 hy.2⟩)
      (fun t ht => hdiff t ⟨lt_trans hm₀.1 ht.1, lt_trans ht.2 hy.2⟩)
    have hmc : deriv ψ m₀ < deriv ψ c :=
      hd_mono hm₀ ⟨lt_trans hm₀.1 hc.1, lt_trans hc.2 hy.2⟩ hc.1
    have hsub : y - m₀ > 0 := sub_pos.mpr hgt
    have heq : ψ y - ψ m₀ = deriv ψ c * (y - m₀) := by
      rw [hslope, div_mul_cancel₀ _ hsub.ne']
    nlinarith

lemma strictConvex_tangent_le {ψ : ℝ → ℝ} {r : ℝ}
    (hcd : ContDiffOn ℝ ⊤ ψ (Ioo 0 r))
    (h2 : ∀ x ∈ Ioo 0 r, 0 < deriv (deriv ψ) x)
    {m₀ y : ℝ} (hm₀ : m₀ ∈ Ioo 0 r) (hy : y ∈ Ioo 0 r) :
    ψ m₀ + deriv ψ m₀ * (y - m₀) ≤ ψ y := by
  by_cases h : y = m₀
  · subst h; simp
  · exact (strictConvex_tangent_lt hcd h2 hm₀ hy h).le

/-- Centered reference sequence strict monotonicity (first half of Theorem 1(2)). -/
theorem refSeq_strict_mono {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    ∀ k : ℕ,
      0 ≤ refLevel d σ ρ k ∧
      refLevel d σ ρ k < refLevel d σ ρ (k + 1) ∧
      refLevel d σ ρ (k + 1) < densityPeak d σ ρ 0 ∧
      0 < refMass d σ ρ k ∧
      refMass d σ ρ k ≤ 1 ∧
      0 < refMass d σ ρ (k + 1) ∧
      refMass d σ ρ (k + 1) < refMass d σ ρ k ∧
      0 < agrsSurvival d σ ρ 0 (k + 1) := by
  have hstep : ∀ (k : ℕ), 0 ≤ refLevel d σ ρ k → refLevel d σ ρ k < densityPeak d σ ρ 0 →
      refLevel d σ ρ k < refLevel d σ ρ (k + 1) ∧
      refLevel d σ ρ (k + 1) < densityPeak d σ ρ 0 ∧
      0 < refMass d σ ρ k ∧ refMass d σ ρ k ≤ 1 ∧
      0 < refMass d σ ρ (k + 1) ∧ refMass d σ ρ (k + 1) < refMass d σ ρ k ∧
      0 < agrsSurvival d σ ρ 0 (k + 1) := by
    intro k hL0 hLpeak
    have hlc := layerCake_superlevel hd hσ hρ 0 hL0 hLpeak
    set w := refMass d σ ρ k
    have hw_eq : w = (proposalMeasure d σ ρ (superlevelSet d σ ρ 0 (refLevel d σ ρ k))).toReal := rfl
    have hw_mem : w ∈ Ioc (0 : ℝ) 1 := hlc.1
    have hS_pos : 0 < survivalAt d σ ρ 0 (refLevel d σ ρ k) := hlc.2.2.2
    have hS_eq : survivalAt d σ ρ 0 (refLevel d σ ρ k) =
        ∫ s in Ioo (0 : ℝ) w, (rearrangement d σ ρ 0 s - refLevel d σ ρ k) := hlc.2.2.1
    have hS_surv : agrsSurvival d σ ρ 0 (k + 1) = survivalAt d σ ρ 0 (refLevel d σ ρ k) := by
      simp only [agrsSurvival, refLevel_eq_agrsLevel_zero]
    have hLnext_gt : refLevel d σ ρ k < refLevel d σ ρ (k + 1) := by
      change refLevel d σ ρ k < refLevel d σ ρ k + survivalAt d σ ρ 0 (refLevel d σ ρ k) / w
      linarith [div_pos hS_pos hw_mem.1]
    have hS_lt : survivalAt d σ ρ 0 (refLevel d σ ρ k) <
        (densityPeak d σ ρ 0 - refLevel d σ ρ k) * w := by
      rw [hS_eq]
      have hint_w : IntegrableOn (fun s => rearrangement d σ ρ 0 s - refLevel d σ ρ k) (Ioo 0 w) :=
        ((integrableOn_rearrangement hd hσ hρ 0).mono_set (Ioo_subset_Ioo_right hw_mem.2)).sub
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      have hint_c : IntegrableOn (fun _ : ℝ => densityPeak d σ ρ 0 - refLevel d σ ρ k) (Ioo 0 w) :=
        integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      have hdiff_pos : 0 < ∫ s in Ioo (0 : ℝ) w,
          ((densityPeak d σ ρ 0 - refLevel d σ ρ k) - (rearrangement d σ ρ 0 s - refLevel d σ ρ k)) := by
        have hsub : Icc (w / 4) (w / 2) ⊆ Ioo (0 : ℝ) w := fun s hs =>
          ⟨by linarith [hs.1, hw_mem.1], by linarith [hs.2, hw_mem.1]⟩
        have hgap : 0 < densityPeak d σ ρ 0 - rearrangement d σ ρ 0 (w / 4) :=
          sub_pos.mpr (rearrangement_mem_Ioo hd hσ hρ 0
            ⟨by linarith [hw_mem.1], lt_of_lt_of_le (by linarith [hw_mem.1]) hw_mem.2⟩).2
        have hint_diff : IntegrableOn (fun s => densityPeak d σ ρ 0 - rearrangement d σ ρ 0 s) (Ioo 0 w) :=
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).sub
            ((integrableOn_rearrangement hd hσ hρ 0).mono_set (Ioo_subset_Ioo_right hw_mem.2))
        have hle1 : ∫ _s in Icc (w / 4) (w / 2), (densityPeak d σ ρ 0 - rearrangement d σ ρ 0 (w / 4)) ≤
            ∫ s in Icc (w / 4) (w / 2), (densityPeak d σ ρ 0 - rearrangement d σ ρ 0 s) := by
          refine setIntegral_mono_on
            (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
            (hint_diff.mono_set hsub)
            measurableSet_Icc fun s hs => ?_
          have hanti := (rearrangement_strictAntiOn hd hσ hρ 0).antitoneOn
            ⟨by linarith [hw_mem.1], lt_of_lt_of_le (by linarith [hw_mem.1]) hw_mem.2⟩
            ⟨(hsub hs).1, lt_of_lt_of_le (hsub hs).2 hw_mem.2⟩ hs.1
          linarith
        have hle2 : ∫ s in Icc (w / 4) (w / 2), (densityPeak d σ ρ 0 - rearrangement d σ ρ 0 s) ≤
            ∫ s in Ioo (0 : ℝ) w,
              ((densityPeak d σ ρ 0 - refLevel d σ ρ k) - (rearrangement d σ ρ 0 s - refLevel d σ ρ k)) := by
          have hcongr : ∀ s : ℝ, (densityPeak d σ ρ 0 - refLevel d σ ρ k) -
              (rearrangement d σ ρ 0 s - refLevel d σ ρ k) =
              densityPeak d σ ρ 0 - rearrangement d σ ρ 0 s := fun _ => by ring
          simp_rw [hcongr]
          exact setIntegral_mono_set
            hint_diff
            (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
              sub_nonneg.mpr (rearrangement_mem_Ioo hd hσ hρ 0
                ⟨hs.1, lt_of_lt_of_le hs.2 hw_mem.2⟩).2.le)
            (Eventually.of_forall hsub)
        have hval : ∫ _s in Icc (w / 4) (w / 2), (densityPeak d σ ρ 0 - rearrangement d σ ρ 0 (w / 4)) =
            (w / 4) * (densityPeak d σ ρ 0 - rearrangement d σ ρ 0 (w / 4)) := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc,
            show w / 2 - w / 4 = w / 4 by ring, ENNReal.toReal_ofReal (by linarith [hw_mem.1]),
            smul_eq_mul]
        nlinarith [mul_pos (by linarith [hw_mem.1] : (0 : ℝ) < w / 4) hgap]
      rw [integral_sub hint_c hint_w, setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hw_mem.1.le, smul_eq_mul, mul_comm] at hdiff_pos
      linarith
    have hLnext_lt : refLevel d σ ρ (k + 1) < densityPeak d σ ρ 0 := by
      change refLevel d σ ρ k + survivalAt d σ ρ 0 (refLevel d σ ρ k) / w < densityPeak d σ ρ 0
      have hdiv : survivalAt d σ ρ 0 (refLevel d σ ρ k) / w < densityPeak d σ ρ 0 - refLevel d σ ρ k :=
        (div_lt_iff₀ hw_mem.1).mpr hS_lt
      linarith
    have hLnext_pos : 0 < refLevel d σ ρ (k + 1) := lt_of_le_of_lt hL0 hLnext_gt
    have hw_next_eq : refMass d σ ρ (k + 1) =
        ballMass d σ ρ 0 (superlevelRadius d σ ρ 0 (refLevel d σ ρ (k + 1))) :=
      proposalMeasure_superlevelSet_eq_ballMass hσ hρ 0 hLnext_pos hLnext_lt.le
    have hw_next_ioo : refMass d σ ρ (k + 1) ∈ Ioo (0 : ℝ) 1 := by
      rw [hw_next_eq]
      exact ballMass_mem_Ioo hd hσ hρ 0 (superlevelRadius_pos hσ hρ 0 hLnext_pos hLnext_lt)
    have hw_next_lt : refMass d σ ρ (k + 1) < w := by
      by_cases hLz : refLevel d σ ρ k = 0
      · have hw1 : w = 1 := by
          dsimp only [w, refMass]
          rw [hLz, superlevelSet_zero d hσ hρ 0, measure_univ, ENNReal.toReal_one]
        rw [hw1]; exact hw_next_ioo.2
      · have hLk_pos : 0 < refLevel d σ ρ k := lt_of_le_of_ne hL0 (Ne.symm hLz)
        have hw_eq' : w = ballMass d σ ρ 0 (superlevelRadius d σ ρ 0 (refLevel d σ ρ k)) :=
          proposalMeasure_superlevelSet_eq_ballMass hσ hρ 0 hLk_pos hLpeak.le
        rw [hw_next_eq, hw_eq']
        have hRlt : superlevelRadius d σ ρ 0 (refLevel d σ ρ (k + 1)) <
            superlevelRadius d σ ρ 0 (refLevel d σ ρ k) := by
          unfold superlevelRadius
          have hlam : 0 < snrRatio σ ρ := snrRatio_pos hσ hρ
          have hrp : 0 < densityPeak d σ ρ 0 := densityPeak_pos d hσ hρ 0
          have hdiv_lt : densityPeak d σ ρ 0 / refLevel d σ ρ (k + 1) <
              densityPeak d σ ρ 0 / refLevel d σ ρ k :=
            div_lt_div_of_pos_left hrp hLk_pos hLnext_gt
          have hlog_lt : Real.log (densityPeak d σ ρ 0 / refLevel d σ ρ (k + 1)) <
              Real.log (densityPeak d σ ρ 0 / refLevel d σ ρ k) :=
            Real.log_lt_log (div_pos hrp hLnext_pos) hdiv_lt
          exact Real.sqrt_lt_sqrt (mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hLnext_pos).mpr hLnext_lt.le)))
            (mul_lt_mul_of_pos_left hlog_lt (by positivity))
        exact ballMass_strictMonoOn hd hσ hρ 0
          (superlevelRadius_pos hσ hρ 0 hLnext_pos hLnext_lt).le
          (superlevelRadius_pos hσ hρ 0 hLk_pos hLpeak).le hRlt
    exact ⟨hLnext_gt, hLnext_lt, hw_mem.1, hw_mem.2, hw_next_ioo.1, hw_next_lt, by rwa [hS_surv]⟩
  have hbase : ∀ k : ℕ, 0 ≤ refLevel d σ ρ k ∧ refLevel d σ ρ k < densityPeak d σ ρ 0 := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl, densityPeak_pos d hσ hρ 0⟩
    | succ k ih =>
      have hs := hstep k ih.1 ih.2
      exact ⟨le_trans ih.1 hs.1.le, hs.2.1⟩
  intro k
  have hb := hbase k
  have hs := hstep k hb.1 hb.2
  exact ⟨hb.1, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩

/-- **Theorem 1(2) (Full Induction):** Centered strict monotonicity and strict radial monotonicity
`u_k^{μ₂} < u_k^{μ₁} ≤ w_k` for all `k ≥ 1` and `‖μ₁‖² < ‖μ₂‖²`. -/
theorem theorem_1_part2 {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    (∀ k : ℕ, refLevel d σ ρ k < refLevel d σ ρ (k + 1) ∧
      refLevel d σ ρ (k + 1) < densityPeak d σ ρ 0 ∧
      0 < refMass d σ ρ (k + 1) ∧ refMass d σ ρ (k + 1) < refMass d σ ρ k ∧
      0 < agrsSurvival d σ ρ 0 (k + 1)) ∧
    (∀ (k : ℕ) (μ μ₁ μ₂ : Fin d → ℝ), 1 ≤ k → normSq μ₁ < normSq μ₂ →
      0 < agrsLevel d σ ρ μ k ∧ agrsLevel d σ ρ μ k < densityPeak d σ ρ μ ∧
      0 < agrsSurvival d σ ρ μ (k + 1) ∧
      0 < (proposalMeasure d σ ρ (superlevelSet d σ ρ μ₂ (agrsLevel d σ ρ μ₂ k))).toReal ∧
      (proposalMeasure d σ ρ (superlevelSet d σ ρ μ₂ (agrsLevel d σ ρ μ₂ k))).toReal <
        (proposalMeasure d σ ρ (superlevelSet d σ ρ μ₁ (agrsLevel d σ ρ μ₁ k))).toReal ∧
      (proposalMeasure d σ ρ (superlevelSet d σ ρ μ₁ (agrsLevel d σ ρ μ₁ k))).toReal ≤
        refMass d σ ρ k) := by
  have href := refSeq_strict_mono hd hσ hρ
  -- Simultaneous induction on k for all μ, μ₁, μ₂:
  have hind : ∀ k : ℕ,
      (∀ μ : Fin d → ℝ,
        0 ≤ agrsLevel d σ ρ μ k ∧
        (1 ≤ k → 0 < agrsLevel d σ ρ μ k) ∧
        agrsLevel d σ ρ μ k < densityPeak d σ ρ μ ∧
        0 < (proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ k))).toReal ∧
        (proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ k))).toReal ≤
          refMass d σ ρ k ∧
        0 < agrsSurvival d σ ρ μ (k + 1)) ∧
      (∀ μ₁ μ₂ : Fin d → ℝ, normSq μ₁ < normSq μ₂ → 1 ≤ k →
        (proposalMeasure d σ ρ (superlevelSet d σ ρ μ₂ (agrsLevel d σ ρ μ₂ k))).toReal <
          (proposalMeasure d σ ρ (superlevelSet d σ ρ μ₁ (agrsLevel d σ ρ μ₁ k))).toReal) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun μ => ?_, fun _ _ _ h => absurd h (by omega)⟩
      have hu1 : (proposalMeasure d σ ρ (superlevelSet d σ ρ μ 0)).toReal = 1 := by
        rw [superlevelSet_zero d hσ hρ μ, measure_univ, ENNReal.toReal_one]
      have hw0 : refMass d σ ρ 0 = 1 := by
        unfold refMass refLevel
        rw [superlevelSet_zero d hσ hρ 0, measure_univ, ENNReal.toReal_one]
      have hlc := layerCake_superlevel hd hσ hρ μ le_rfl (densityPeak_pos d hσ hρ μ)
      exact ⟨le_rfl, fun h => absurd h (by omega), densityPeak_pos d hσ hρ μ,
        by simp [agrsLevel, hu1], by simp [agrsLevel, hu1, hw0], by simpa [agrsSurvival, agrsLevel] using hlc.2.2.2⟩
    | succ k ih =>
      set w := refMass d σ ρ k
      have hw_pos : 0 < w := (href k).2.2.2.1
      have hw_le1 : w ≤ 1 := (href k).2.2.2.2.1
      -- First prove the level/mass/survival bounds for every μ at k + 1
      have hL_bounds : ∀ μ : Fin d → ℝ,
          0 < agrsLevel d σ ρ μ (k + 1) ∧
          agrsLevel d σ ρ μ (k + 1) < densityPeak d σ ρ μ ∧
          0 < (proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ (k + 1)))).toReal ∧
          (proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ (k + 1)))).toReal < 1 ∧
          0 < agrsSurvival d σ ρ μ (k + 2) := by
        intro μ
        have ihμ := ih.1 μ
        have hlc := layerCake_superlevel hd hσ hρ μ ihμ.1 ihμ.2.2.1
        set u := (proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ k))).toReal
        have hu_pos : 0 < u := ihμ.2.2.2.1
        have hu_le_w : u ≤ w := ihμ.2.2.2.2.1
        have hu_le1 : u ≤ 1 := le_trans hu_le_w hw_le1
        have hS_pos : 0 < survivalAt d σ ρ μ (agrsLevel d σ ρ μ k) := hlc.2.2.2
        have hL_pos : 0 < agrsLevel d σ ρ μ (k + 1) := by
          change 0 < agrsLevel d σ ρ μ k + survivalAt d σ ρ μ (agrsLevel d σ ρ μ k) / w
          linarith [ihμ.1, div_pos hS_pos hw_pos]
        have hS_lt : survivalAt d σ ρ μ (agrsLevel d σ ρ μ k) <
            (densityPeak d σ ρ μ - agrsLevel d σ ρ μ k) * u := by
          rw [hlc.2.2.1]
          have hint_u : IntegrableOn (fun s => rearrangement d σ ρ μ s - agrsLevel d σ ρ μ k) (Ioo 0 u) :=
            ((integrableOn_rearrangement hd hσ hρ μ).mono_set (Ioo_subset_Ioo_right hu_le1)).sub
              (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          have hint_c : IntegrableOn (fun _ : ℝ => densityPeak d σ ρ μ - agrsLevel d σ ρ μ k) (Ioo 0 u) :=
            integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
          have hsub : Icc (u / 4) (u / 2) ⊆ Ioo (0 : ℝ) u := fun s hs =>
            ⟨by linarith [hs.1, hu_pos], by linarith [hs.2, hu_pos]⟩
          have hgap : 0 < densityPeak d σ ρ μ - rearrangement d σ ρ μ (u / 4) :=
            sub_pos.mpr (rearrangement_mem_Ioo hd hσ hρ μ
              ⟨by linarith [hu_pos], lt_of_lt_of_le (by linarith [hu_pos]) hu_le1⟩).2
          have hdiff_pos : 0 < ∫ s in Ioo (0 : ℝ) u,
              ((densityPeak d σ ρ μ - agrsLevel d σ ρ μ k) -
                (rearrangement d σ ρ μ s - agrsLevel d σ ρ μ k)) := by
            have hcongr : ∀ s : ℝ, (densityPeak d σ ρ μ - agrsLevel d σ ρ μ k) -
                (rearrangement d σ ρ μ s - agrsLevel d σ ρ μ k) =
                densityPeak d σ ρ μ - rearrangement d σ ρ μ s := fun _ => by ring
            simp_rw [hcongr]
            have hint_diff : IntegrableOn (fun s => densityPeak d σ ρ μ - rearrangement d σ ρ μ s) (Ioo 0 u) :=
              (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).sub
                ((integrableOn_rearrangement hd hσ hρ μ).mono_set (Ioo_subset_Ioo_right hu_le1))
            have hle1 : ∫ _s in Icc (u / 4) (u / 2), (densityPeak d σ ρ μ - rearrangement d σ ρ μ (u / 4)) ≤
                ∫ s in Icc (u / 4) (u / 2), (densityPeak d σ ρ μ - rearrangement d σ ρ μ s) := by
              refine setIntegral_mono_on
                (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
                (hint_diff.mono_set hsub)
                measurableSet_Icc fun s hs => ?_
              have hanti := (rearrangement_strictAntiOn hd hσ hρ μ).antitoneOn
                ⟨by linarith [hu_pos], lt_of_lt_of_le (by linarith [hu_pos]) hu_le1⟩
                ⟨(hsub hs).1, lt_of_lt_of_le (hsub hs).2 hu_le1⟩ hs.1
              linarith
            have hle2 : ∫ s in Icc (u / 4) (u / 2), (densityPeak d σ ρ μ - rearrangement d σ ρ μ s) ≤
                ∫ s in Ioo (0 : ℝ) u, (densityPeak d σ ρ μ - rearrangement d σ ρ μ s) :=
              setIntegral_mono_set
                hint_diff
                (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
                  sub_nonneg.mpr (rearrangement_mem_Ioo hd hσ hρ μ
                    ⟨hs.1, lt_of_lt_of_le hs.2 hu_le1⟩).2.le)
                (Eventually.of_forall hsub)
            have hval : ∫ _s in Icc (u / 4) (u / 2), (densityPeak d σ ρ μ - rearrangement d σ ρ μ (u / 4)) =
                (u / 4) * (densityPeak d σ ρ μ - rearrangement d σ ρ μ (u / 4)) := by
              rw [setIntegral_const, Measure.real, Real.volume_Icc,
                show u / 2 - u / 4 = u / 4 by ring, ENNReal.toReal_ofReal (by linarith [hu_pos]),
                smul_eq_mul]
            nlinarith [mul_pos (by linarith [hu_pos] : (0 : ℝ) < u / 4) hgap]
          rw [integral_sub hint_c hint_u, setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hu_pos.le, smul_eq_mul, mul_comm] at hdiff_pos
          linarith
        have hS_lt_w : survivalAt d σ ρ μ (agrsLevel d σ ρ μ k) <
            (densityPeak d σ ρ μ - agrsLevel d σ ρ μ k) * w := by
          have hpos_diff : 0 < densityPeak d σ ρ μ - agrsLevel d σ ρ μ k := sub_pos.mpr ihμ.2.2.1
          nlinarith
        have hL_lt : agrsLevel d σ ρ μ (k + 1) < densityPeak d σ ρ μ := by
          change agrsLevel d σ ρ μ k + survivalAt d σ ρ μ (agrsLevel d σ ρ μ k) / w < densityPeak d σ ρ μ
          have hdiv : survivalAt d σ ρ μ (agrsLevel d σ ρ μ k) / w <
              densityPeak d σ ρ μ - agrsLevel d σ ρ μ k := (div_lt_iff₀ hw_pos).mpr hS_lt_w
          linarith
        have hu_next_eq : (proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ (k + 1)))).toReal =
            ballMass d σ ρ μ (superlevelRadius d σ ρ μ (agrsLevel d σ ρ μ (k + 1))) :=
          proposalMeasure_superlevelSet_eq_ballMass hσ hρ μ hL_pos hL_lt.le
        have hu_next_ioo := ballMass_mem_Ioo hd hσ hρ μ (superlevelRadius_pos hσ hρ μ hL_pos hL_lt)
        have hlc_next := layerCake_superlevel hd hσ hρ μ hL_pos.le hL_lt
        exact ⟨hL_pos, hL_lt, by rw [hu_next_eq]; exact hu_next_ioo.1,
          by rw [hu_next_eq]; exact hu_next_ioo.2, hlc_next.2.2.2⟩
      -- Next prove strict radial monotonicity u_{k+1}^{μ₂} < u_{k+1}^{μ₁} for normSq μ₁ < normSq μ₂
      have hstrict : ∀ μ₁ μ₂ : Fin d → ℝ, normSq μ₁ < normSq μ₂ →
          (proposalMeasure d σ ρ (superlevelSet d σ ρ μ₂ (agrsLevel d σ ρ μ₂ (k + 1)))).toReal <
            (proposalMeasure d σ ρ (superlevelSet d σ ρ μ₁ (agrsLevel d σ ρ μ₁ (k + 1)))).toReal := by
        intro μ₁ μ₂ hμ
        have hpsi := theorem_1_part1 hd hσ hρ hμ
        let ψ := transferMap d σ ρ μ₂ μ₁
        have ih1 := ih.1 μ₁
        have ih2 := ih.1 μ₂
        set L1 := agrsLevel d σ ρ μ₁ k
        set L2 := agrsLevel d σ ρ μ₂ k
        set u1 := (proposalMeasure d σ ρ (superlevelSet d σ ρ μ₁ L1)).toReal
        set u2 := (proposalMeasure d σ ρ (superlevelSet d σ ρ μ₂ L2)).toReal
        -- Integral formula: L_{k+1}^{μ_i} = (1 / w) ∫_0^w max(r_{μ_i}^↓(s), L_k^{μ_i}) ds
        have hL_avg : ∀ μ : Fin d → ℝ,
            agrsLevel d σ ρ μ (k + 1) =
              (1 / w) * ∫ s in Ioo (0 : ℝ) w, max (rearrangement d σ ρ μ s) (agrsLevel d σ ρ μ k) := by
          intro μ
          have ihμ := ih.1 μ
          set Lμ := agrsLevel d σ ρ μ k
          set uμ := (proposalMeasure d σ ρ (superlevelSet d σ ρ μ Lμ)).toReal
          have huμ_pos : 0 < uμ := ihμ.2.2.2.1
          have huμ_le_w : uμ ≤ w := ihμ.2.2.2.2.1
          have hlcμ := layerCake_superlevel hd hσ hρ μ ihμ.1 ihμ.2.2.1
          have hmax_eq : ∀ s ∈ Ioo (0 : ℝ) w,
              max (rearrangement d σ ρ μ s) Lμ =
                Lμ + (Ioo (0 : ℝ) uμ).indicator (fun t => rearrangement d σ ρ μ t - Lμ) s := by
            intro s hs
            have hs_ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_lt_of_le hs.2 hw_le1⟩
            by_cases hsu : s < uμ
            · have hge : Lμ ≤ rearrangement d σ ρ μ s := by
                by_cases hLz : Lμ = 0
                · rw [hLz]; exact (rearrangement_mem_Ioo hd hσ hρ μ hs_ioo).1.le
                · have hLpos : 0 < Lμ := lt_of_le_of_ne ihμ.1 (Ne.symm hLz)
                  have hu_eq : uμ = ballMass d σ ρ μ (superlevelRadius d σ ρ μ Lμ) :=
                    proposalMeasure_superlevelSet_eq_ballMass hσ hρ μ hLpos ihμ.2.2.1.le
                  have hu_ioo : uμ ∈ Ioo (0 : ℝ) 1 := by
                    rw [hu_eq]; exact ballMass_mem_Ioo hd hσ hρ μ (superlevelRadius_pos hσ hρ μ hLpos ihμ.2.2.1)
                  have hru : rearrangement d σ ρ μ uμ = Lμ := by
                    rw [hu_eq]; exact rearrangement_ballMass_superlevel hd hσ hρ μ hLpos ihμ.2.2.1
                  rw [← hru]
                  exact (rearrangement_strictAntiOn hd hσ hρ μ hs_ioo hu_ioo hsu).le
              rw [Set.indicator_of_mem (show s ∈ Ioo (0 : ℝ) uμ from ⟨hs.1, hsu⟩),
                max_eq_left hge]; ring
            · push Not at hsu
              have hle : rearrangement d σ ρ μ s ≤ Lμ := by
                by_cases hLz : Lμ = 0
                · exfalso
                  have hu1 : uμ = 1 := by
                    dsimp only [uμ]; rw [hLz, superlevelSet_zero d hσ hρ μ, measure_univ, ENNReal.toReal_one]
                  linarith [hs.2, hw_le1]
                · have hLpos : 0 < Lμ := lt_of_le_of_ne ihμ.1 (Ne.symm hLz)
                  have hu_eq : uμ = ballMass d σ ρ μ (superlevelRadius d σ ρ μ Lμ) :=
                    proposalMeasure_superlevelSet_eq_ballMass hσ hρ μ hLpos ihμ.2.2.1.le
                  have hu_ioo : uμ ∈ Ioo (0 : ℝ) 1 := by
                    rw [hu_eq]; exact ballMass_mem_Ioo hd hσ hρ μ (superlevelRadius_pos hσ hρ μ hLpos ihμ.2.2.1)
                  have hru : rearrangement d σ ρ μ uμ = Lμ := by
                    rw [hu_eq]; exact rearrangement_ballMass_superlevel hd hσ hρ μ hLpos ihμ.2.2.1
                  rw [← hru]
                  exact (rearrangement_strictAntiOn hd hσ hρ μ).antitoneOn hu_ioo hs_ioo hsu
              rw [indicator_of_notMem (fun h => not_lt_of_ge hsu h.2), max_eq_right hle, add_zero]
          have hint_ind : IntegrableOn
              ((Ioo (0 : ℝ) uμ).indicator (fun t => rearrangement d σ ρ μ t - Lμ)) (Ioo (0 : ℝ) w) := by
            rw [integrableOn_indicator_iff
                (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) uμ)).nullMeasurableSet,
              inter_eq_left.mpr (Ioo_subset_Ioo_right huμ_le_w)]
            exact ((integrableOn_rearrangement hd hσ hρ μ).mono_set
              (Ioo_subset_Ioo_right (le_trans huμ_le_w hw_le1))).sub
              (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          rw [setIntegral_congr_fun measurableSet_Ioo hmax_eq,
            integral_add (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) hint_ind,
            setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hw_pos.le, smul_eq_mul,
            setIntegral_indicator measurableSet_Ioo,
            inter_eq_right.mpr (Ioo_subset_Ioo_right huμ_le_w), ← hlcμ.2.2.1]
          change Lμ + survivalAt d σ ρ μ Lμ / w = (1 / w) * (w * Lμ + survivalAt d σ ρ μ Lμ)
          field_simp [hw_pos.ne']
        -- Pointwise comparison: max(r₂↓(s), L2) ≥ ψ(max(r₁↓(s), L1)) on (0, w)
        let Y : ℝ → ℝ := fun s => max (rearrangement d σ ρ μ₁ s) L1
        have hY_mem : ∀ s ∈ Ioo (0 : ℝ) w, Y s ∈ Ioo 0 (densityPeak d σ ρ μ₁) := by
          intro s hs
          have hrm := rearrangement_mem_Ioo hd hσ hρ μ₁ ⟨hs.1, lt_of_lt_of_le hs.2 hw_le1⟩
          exact ⟨lt_of_lt_of_le hrm.1 (le_max_left _ _), max_lt hrm.2 ih1.2.2.1⟩
        have hcomp_pt : ∀ s ∈ Ioo (0 : ℝ) w,
            ψ (Y s) ≤ max (rearrangement d σ ρ μ₂ s) L2 := by
          intro s hs
          have hs_ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_lt_of_le hs.2 hw_le1⟩
          by_cases hk0 : k = 0
          · subst hk0
            have hL1z : L1 = 0 := rfl
            have hL2z : L2 = 0 := rfl
            have h1 : Y s = rearrangement d σ ρ μ₁ s :=
              max_eq_left (by rw [hL1z]; exact (rearrangement_mem_Ioo hd hσ hρ μ₁ hs_ioo).1.le)
            have h2 : max (rearrangement d σ ρ μ₂ s) L2 = rearrangement d σ ρ μ₂ s :=
              max_eq_left (by rw [hL2z]; exact (rearrangement_mem_Ioo hd hσ hρ μ₂ hs_ioo).1.le)
            rw [h1, h2]
            exact (transferMap_rearrangement hd hσ hρ μ₂ μ₁ hs_ioo).le
          · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
            have hL1_pos : 0 < L1 := ih1.2.1 hk1
            have hL2_pos : 0 < L2 := ih2.2.1 hk1
            have hu_lt : u2 < u1 := ih.2 μ₁ μ₂ hμ hk1
            have hu1_eq : u1 = ballMass d σ ρ μ₁ (superlevelRadius d σ ρ μ₁ L1) :=
              proposalMeasure_superlevelSet_eq_ballMass hσ hρ μ₁ hL1_pos ih1.2.2.1.le
            have hu2_eq : u2 = ballMass d σ ρ μ₂ (superlevelRadius d σ ρ μ₂ L2) :=
              proposalMeasure_superlevelSet_eq_ballMass hσ hρ μ₂ hL2_pos ih2.2.2.1.le
            have hu1_ioo : u1 ∈ Ioo (0 : ℝ) 1 := by
              rw [hu1_eq]; exact ballMass_mem_Ioo hd hσ hρ μ₁ (superlevelRadius_pos hσ hρ μ₁ hL1_pos ih1.2.2.1)
            have hu2_ioo : u2 ∈ Ioo (0 : ℝ) 1 := by
              rw [hu2_eq]; exact ballMass_mem_Ioo hd hσ hρ μ₂ (superlevelRadius_pos hσ hρ μ₂ hL2_pos ih2.2.2.1)
            have hL1_eq : rearrangement d σ ρ μ₁ u1 = L1 := by
              rw [hu1_eq]; exact rearrangement_ballMass_superlevel hd hσ hρ μ₁ hL1_pos ih1.2.2.1
            have hL2_eq : rearrangement d σ ρ μ₂ u2 = L2 := by
              rw [hu2_eq]; exact rearrangement_ballMass_superlevel hd hσ hρ μ₂ hL2_pos ih2.2.2.1
            have hpsi_L1_lt_L2 : ψ L1 < L2 := by
              rw [← hL1_eq, ← hL2_eq]
              change transferMap d σ ρ μ₂ μ₁ (rearrangement d σ ρ μ₁ u1) < rearrangement d σ ρ μ₂ u2
              rw [transferMap_rearrangement hd hσ hρ μ₂ μ₁ hu1_ioo]
              exact rearrangement_strictAntiOn hd hσ hρ μ₂ hu2_ioo hu1_ioo hu_lt
            by_cases hmax : L1 ≤ rearrangement d σ ρ μ₁ s
            · have hY_eq : Y s = rearrangement d σ ρ μ₁ s := max_eq_left hmax
              rw [hY_eq]
              change transferMap d σ ρ μ₂ μ₁ (rearrangement d σ ρ μ₁ s) ≤ _
              rw [transferMap_rearrangement hd hσ hρ μ₂ μ₁ hs_ioo]
              exact le_max_left _ _
            · push Not at hmax
              have hY_eq : Y s = L1 := max_eq_right hmax.le
              rw [hY_eq]
              exact le_trans hpsi_L1_lt_L2.le (le_max_right _ _)
        -- Strict Jensen: (1 / w) ∫_0^w ψ(Y s) ds > ψ(m₀) where m₀ = L_{k+1}^{μ₁}
        set m₀ := agrsLevel d σ ρ μ₁ (k + 1)
        have hm₀_mem : m₀ ∈ Ioo 0 (densityPeak d σ ρ μ₁) := ⟨(hL_bounds μ₁).1, (hL_bounds μ₁).2.1⟩
        have hY_int : IntegrableOn Y (Ioo (0 : ℝ) w) := by
          have h1 := (integrableOn_rearrangement hd hσ hρ μ₁).mono_set (Ioo_subset_Ioo_right hw_le1)
          have h2 : IntegrableOn (fun _ : ℝ => L1) (Ioo (0 : ℝ) w) :=
            integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
          exact h1.sup h2
        have hY_avg : ∫ s in Ioo (0 : ℝ) w, (Y s - m₀) = 0 := by
          rw [integral_sub hY_int (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)),
            setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hw_pos.le, smul_eq_mul]
          have havg := hL_avg μ₁
          change m₀ = (1 / w) * ∫ s in Ioo (0 : ℝ) w, Y s at havg
          have hm : w * m₀ = ∫ s in Ioo (0 : ℝ) w, Y s := by
            rw [havg]; field_simp [hw_pos.ne']
          linarith
        have hmax2_int : IntegrableOn (fun s => max (rearrangement d σ ρ μ₂ s) L2) (Ioo (0 : ℝ) w) :=
          ((integrableOn_rearrangement hd hσ hρ μ₂).mono_set (Ioo_subset_Ioo_right hw_le1)).sup
            (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        have hY_cont : ContinuousOn Y (Ioo (0 : ℝ) w) := fun s hs =>
          ((rearrangement_continuousOn hd hσ hρ μ₁).mono (Ioo_subset_Ioo_right hw_le1) s hs).max
            continuousWithinAt_const
        have hpsiY_cont : ContinuousOn (fun s => ψ (Y s)) (Ioo (0 : ℝ) w) :=
          hpsi.1.continuousOn.comp hY_cont hY_mem
        have hpsiY_int : IntegrableOn (fun s => ψ (Y s)) (Ioo (0 : ℝ) w) := by
          refine hmax2_int.mono' (hpsiY_cont.aestronglyMeasurable measurableSet_Ioo) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hpos_psi : 0 < ψ (Y s) := by
            have hs_ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_lt_of_le hs.2 hw_le1⟩
            -- ψ > 0 on (0, r₁*) since transferMap = r₂* * exp(...) > 0
            unfold ψ transferMap rearrangement
            have := densityPeak_pos d hσ hρ μ₂; positivity
          rw [Real.norm_eq_abs, abs_of_pos hpos_psi]
          exact hcomp_pt s hs
        -- Nonnegative tangent gap G(s) = ψ(Y s) - (ψ m₀ + deriv ψ m₀ * (Y s - m₀))
        let G : ℝ → ℝ := fun s => ψ (Y s) - (ψ m₀ + deriv ψ m₀ * (Y s - m₀))
        have hG_nn : ∀ s ∈ Ioo (0 : ℝ) w, 0 ≤ G s := fun s hs =>
          sub_nonneg.mpr (strictConvex_tangent_le hpsi.1 hpsi.2.2.2 hm₀_mem (hY_mem s hs))
        have hG_int : IntegrableOn G (Ioo (0 : ℝ) w) :=
          hpsiY_int.sub ((integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).add
            ((hY_int.sub (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))).const_mul _))
        have hG_cont : ContinuousOn G (Ioo (0 : ℝ) w) :=
          hpsiY_cont.sub (continuousOn_const.add
            ((hY_cont.sub continuousOn_const).const_mul _))
        -- Find a point s₀ ∈ (0, u1) ⊆ (0, w) where Y s₀ ≠ m₀, hence G s₀ > 0!
        have hex_pos : ∃ s₀ ∈ Ioo (0 : ℝ) w, 0 < G s₀ := by
          have hu1_pos : 0 < u1 := ih1.2.2.2.1
          have hu1_le_w : u1 ≤ w := ih1.2.2.2.2.1
          have hs1_mem : u1 / 4 ∈ Ioo (0 : ℝ) w := ⟨by linarith, by linarith⟩
          have hs2_mem : u1 / 2 ∈ Ioo (0 : ℝ) w := ⟨by linarith, by linarith⟩
          -- On (0, u1), Y s = rearrangement d σ ρ μ₁ s is strictly decreasing, so Y(u1/4) > Y(u1/2)
          have hY_gt : Y (u1 / 2) < Y (u1 / 4) := by
            have h1_lt : u1 / 4 < u1 / 2 := by linarith
            have hs1_ioo : u1 / 4 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, lt_of_lt_of_le (by linarith) hw_le1⟩
            have hs2_ioo : u1 / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, lt_of_lt_of_le (by linarith) hw_le1⟩
            have hr_gt : rearrangement d σ ρ μ₁ (u1 / 2) < rearrangement d σ ρ μ₁ (u1 / 4) :=
              rearrangement_strictAntiOn hd hσ hρ μ₁ hs1_ioo hs2_ioo h1_lt
            have hge1 : L1 ≤ rearrangement d σ ρ μ₁ (u1 / 2) := by
              by_cases hLz : L1 = 0
              · rw [hLz]; exact (rearrangement_mem_Ioo hd hσ hρ μ₁ hs2_ioo).1.le
              · have hLpos : 0 < L1 := lt_of_le_of_ne ih1.1 (Ne.symm hLz)
                have hu1_eq : u1 = ballMass d σ ρ μ₁ (superlevelRadius d σ ρ μ₁ L1) :=
                  proposalMeasure_superlevelSet_eq_ballMass hσ hρ μ₁ hLpos ih1.2.2.1.le
                have hu1_ioo : u1 ∈ Ioo (0 : ℝ) 1 := by
                  rw [hu1_eq]; exact ballMass_mem_Ioo hd hσ hρ μ₁ (superlevelRadius_pos hσ hρ μ₁ hLpos ih1.2.2.1)
                rw [← (by rw [hu1_eq]; exact rearrangement_ballMass_superlevel hd hσ hρ μ₁ hLpos ih1.2.2.1 :
                  rearrangement d σ ρ μ₁ u1 = L1)]
                exact (rearrangement_strictAntiOn hd hσ hρ μ₁ hs2_ioo hu1_ioo (by linarith)).le
            have hY1 : Y (u1 / 4) = rearrangement d σ ρ μ₁ (u1 / 4) := max_eq_left (le_trans hge1 hr_gt.le)
            have hY2 : Y (u1 / 2) = rearrangement d σ ρ μ₁ (u1 / 2) := max_eq_left hge1
            rw [hY1, hY2]; exact hr_gt
          by_cases heq : Y (u1 / 4) = m₀
          · refine ⟨u1 / 2, hs2_mem, sub_pos.mpr (strictConvex_tangent_lt hpsi.1 hpsi.2.2.2 hm₀_mem
              (hY_mem _ hs2_mem) (by linarith))⟩
          · refine ⟨u1 / 4, hs1_mem, sub_pos.mpr (strictConvex_tangent_lt hpsi.1 hpsi.2.2.2 hm₀_mem
              (hY_mem _ hs1_mem) heq)⟩
        rcases hex_pos with ⟨s₀, hs₀_mem, hGs₀⟩
        have hG_int_pos : 0 < ∫ s in Ioo (0 : ℝ) w, G s := by
          have hcont_at : ContinuousAt G s₀ := hG_cont.continuousAt (isOpen_Ioo.mem_nhds hs₀_mem)
          have hnhds : { s | G s₀ / 2 < G s } ∈ 𝓝 s₀ :=
            hcont_at.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hGs₀))
          rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds (isOpen_Ioo.mem_nhds hs₀_mem))
            with ⟨δ, hδ, hball⟩
          let a := s₀ - δ / 2
          let b := s₀ + δ / 2
          have hsub : Icc a b ⊆ Ioo (0 : ℝ) w := fun s hs => by
            dsimp only [a, b] at hs
            have hdist : dist s s₀ < δ := by
              rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
            exact (hball hdist).2
          have hlow : ∀ s ∈ Icc a b, G s₀ / 2 ≤ G s := fun s hs => by
            dsimp only [a, b] at hs
            have hdist : dist s s₀ < δ := by
              rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
            exact (hball hdist).1.le
          have h1 : ∫ _s in Icc a b, (G s₀ / 2) ≤ ∫ s in Icc a b, G s :=
            setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
              (hG_int.mono_set hsub) measurableSet_Icc hlow
          have h2 : ∫ s in Icc a b, G s ≤ ∫ s in Ioo (0 : ℝ) w, G s :=
            setIntegral_mono_set hG_int
              (ae_restrict_of_forall_mem measurableSet_Ioo hG_nn) (Eventually.of_forall hsub)
          have hval : ∫ _s in Icc a b, (G s₀ / 2) = δ * (G s₀ / 2) := by
            rw [setIntegral_const, Measure.real, Real.volume_Icc,
              show b - a = δ by dsimp [a, b]; ring, ENNReal.toReal_ofReal hδ.le, smul_eq_mul]
          linarith [mul_pos hδ (half_pos hGs₀)]
        have hG_eval : ∫ s in Ioo (0 : ℝ) w, G s = (∫ s in Ioo (0 : ℝ) w, ψ (Y s)) - w * ψ m₀ := by
          dsimp only [G]
          have hc_int : IntegrableOn (fun _ : ℝ => ψ m₀) (Ioo (0 : ℝ) w) :=
            integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
          have hlin_int : IntegrableOn (fun s => deriv ψ m₀ * (Y s - m₀)) (Ioo (0 : ℝ) w) :=
            (hY_int.sub (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))).const_mul _
          have hsum_int : IntegrableOn (fun s => ψ m₀ + deriv ψ m₀ * (Y s - m₀)) (Ioo (0 : ℝ) w) :=
            hc_int.add hlin_int
          rw [integral_sub hpsiY_int hsum_int,
            integral_add hc_int hlin_int,
            setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hw_pos.le, smul_eq_mul, integral_const_mul, hY_avg, mul_zero, add_zero]
        have hL2_gt_psi : ψ m₀ < agrsLevel d σ ρ μ₂ (k + 1) := by
          rw [hL_avg μ₂]
          have hmono_int : ∫ s in Ioo (0 : ℝ) w, ψ (Y s) ≤
              ∫ s in Ioo (0 : ℝ) w, max (rearrangement d σ ρ μ₂ s) L2 :=
            setIntegral_mono_on hpsiY_int hmax2_int measurableSet_Ioo hcomp_pt
          have h1 : w * ψ m₀ < ∫ s in Ioo (0 : ℝ) w, max (rearrangement d σ ρ μ₂ s) L2 := by linarith
          have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 1 / w)
          have hcancel : (1 / w) * (w * ψ m₀) = ψ m₀ := by field_simp [hw_pos.ne']
          linarith
        -- Convert ψ(L_{k+1}^{μ₁}) < L_{k+1}^{μ₂} to u_{k+1}^{μ₂} < u_{k+1}^{μ₁}
        set u1' := (proposalMeasure d σ ρ (superlevelSet d σ ρ μ₁ (agrsLevel d σ ρ μ₁ (k + 1)))).toReal
        set u2' := (proposalMeasure d σ ρ (superlevelSet d σ ρ μ₂ (agrsLevel d σ ρ μ₂ (k + 1)))).toReal
        have hu1'_ioo : u1' ∈ Ioo (0 : ℝ) 1 := ⟨(hL_bounds μ₁).2.2.1, (hL_bounds μ₁).2.2.2.1⟩
        have hu2'_ioo : u2' ∈ Ioo (0 : ℝ) 1 := ⟨(hL_bounds μ₂).2.2.1, (hL_bounds μ₂).2.2.2.1⟩
        have hr1' : rearrangement d σ ρ μ₁ u1' = m₀ := by
          have heq := proposalMeasure_superlevelSet_eq_ballMass hσ hρ μ₁ (hL_bounds μ₁).1 (hL_bounds μ₁).2.1.le
          change u1' = _ at heq
          rw [heq]; exact rearrangement_ballMass_superlevel hd hσ hρ μ₁ (hL_bounds μ₁).1 (hL_bounds μ₁).2.1
        have hr2' : rearrangement d σ ρ μ₂ u2' = agrsLevel d σ ρ μ₂ (k + 1) := by
          have heq := proposalMeasure_superlevelSet_eq_ballMass hσ hρ μ₂ (hL_bounds μ₂).1 (hL_bounds μ₂).2.1.le
          change u2' = _ at heq
          rw [heq]; exact rearrangement_ballMass_superlevel hd hσ hρ μ₂ (hL_bounds μ₂).1 (hL_bounds μ₂).2.1
        have hrearr_lt : rearrangement d σ ρ μ₂ u1' < rearrangement d σ ρ μ₂ u2' := by
          rw [hr2', ← transferMap_rearrangement hd hσ hρ μ₂ μ₁ hu1'_ioo, hr1']
          exact hL2_gt_psi
        by_contra hnot
        push Not at hnot
        have hge := (rearrangement_strictAntiOn hd hσ hρ μ₂).antitoneOn hu1'_ioo hu2'_ioo hnot
        linarith
      refine ⟨fun μ => ?_, fun μ₁ μ₂ hμ _ => hstrict μ₁ μ₂ hμ⟩
      have hb := hL_bounds μ
      have hu_le_ref : (proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ (k + 1)))).toReal ≤
          refMass d σ ρ (k + 1) := by
        by_cases hμ0 : μ = 0
        · subst hμ0; simp [refMass, refLevel_eq_agrsLevel_zero]
        · have hpos : normSq (0 : Fin d → ℝ) < normSq μ := by
            simp only [normSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, Finset.sum_const_zero]
            have hex : ∃ i : Fin d, μ i ≠ 0 := by
              by_contra hall; push Not at hall; exact hμ0 (funext hall)
            rcases hex with ⟨i, hi⟩
            exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
              (Finset.single_le_sum (fun j _ => sq_nonneg (μ j)) (Finset.mem_univ i))
          have hlt := hstrict 0 μ hpos
          simpa [refMass, refLevel_eq_agrsLevel_zero] using hlt.le
      exact ⟨hb.1.le, fun _ => hb.1, hb.2.1, hb.2.2.1, hu_le_ref, hb.2.2.2.2⟩
  refine ⟨fun k => ?_, fun k μ μ₁ μ₂ hk hμ => ?_⟩
  · have h := href k
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  · have h := hind k
    exact ⟨(h.1 μ).2.1 hk, (h.1 μ).2.2.1, (h.1 μ).2.2.2.2.2,
      (h.1 μ₂).2.2.2.1, h.2 μ₁ μ₂ hμ hk, (h.1 μ₁).2.2.2.2.1⟩

/-! ### Continuity of `(L_k^μ, S_{k+1}^μ, R_k^μ)` in `μ` -/

theorem continuous_agrsLevel_and_survival {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ}
    (hσ : 0 < σ) (hρ : 0 < ρ) :
    ∀ k : ℕ,
      Continuous (fun μ : Fin d → ℝ => agrsLevel d σ ρ μ k) ∧
      Continuous (fun μ : Fin d → ℝ => agrsSurvival d σ ρ μ (k + 1)) := by
  have hpart2 := theorem_1_part2 hd hσ hρ
  have hsP : 0 < proposalStd σ ρ := proposalStd_pos hσ hρ
  have hlam : 0 < snrRatio σ ρ := snrRatio_pos hσ hρ
  have h1lam : 0 < Real.sqrt (1 + snrRatio σ ρ) := Real.sqrt_pos.mpr (by positivity)
  intro k
  induction k with
  | zero =>
    have hL0 : Continuous (fun μ : Fin d → ℝ => agrsLevel d σ ρ μ 0) := continuous_const
    have hS1 : (fun μ : Fin d → ℝ => agrsSurvival d σ ρ μ 1) = fun _ => 1 := by
      ext μ
      simp only [agrsSurvival, agrsLevel, survivalAt, superlevelSet_zero d hσ hρ μ]
      simp [measure_univ]
    exact ⟨hL0, by rw [hS1]; exact continuous_const⟩
  | succ k ih =>
    have hLk : Continuous (fun μ : Fin d → ℝ => agrsLevel d σ ρ μ (k + 1)) := by
      have heq : (fun μ : Fin d → ℝ => agrsLevel d σ ρ μ (k + 1)) =
          fun μ => agrsLevel d σ ρ μ k + agrsSurvival d σ ρ μ (k + 1) / refMass d σ ρ k := rfl
      rw [heq]
      exact ih.1.add (ih.2.div_const _)
    -- For k + 1 ≥ 1, 0 < L_{k+1}^μ < r_μ^*, so R_{k+1}^μ is continuous and P(H), Q(H) are continuous!
    have hR_cont : Continuous (fun μ : Fin d → ℝ =>
        superlevelRadius d σ ρ μ (agrsLevel d σ ρ μ (k + 1))) := by
      unfold superlevelRadius
      refine Real.continuous_sqrt.comp (continuous_const.mul (Continuous.log ?_ ?_))
      · have hpeak_cont : Continuous (fun μ : Fin d → ℝ => densityPeak d σ ρ μ) := by
          unfold densityPeak normSq; fun_prop
        exact hpeak_cont.div hLk fun μ =>
          (hpart2.2 (k + 1) μ 0 (fun _ => 1) (by omega) (by
            simp only [normSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, Finset.sum_const_zero, one_pow, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]; exact_mod_cast hd)).1.ne'
      · intro μ
        have hb := hpart2.2 (k + 1) μ 0 (fun _ => 1) (by omega) (by
          simp only [normSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, Finset.sum_const_zero, one_pow, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]; exact_mod_cast hd)
        exact (div_pos (densityPeak_pos d hσ hρ μ) hb.1).ne'
    have hP_cont : Continuous (fun μ : Fin d → ℝ =>
        (proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ (k + 1)))).toReal) := by
      have heq : (fun μ : Fin d → ℝ =>
          (proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ (k + 1)))).toReal) =
          fun μ => stdBallMassSmooth d (normShift σ ρ μ,
            superlevelRadius d σ ρ μ (agrsLevel d σ ρ μ (k + 1))) := by
        ext μ
        have hb := hpart2.2 (k + 1) μ 0 (fun _ => 1) (by omega) (by
          simp only [normSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, Finset.sum_const_zero, one_pow, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]; exact_mod_cast hd)
        rw [proposalMeasure_superlevelSet_eq_ballMass hσ hρ μ hb.1 hb.2.1.le,
          ballMass_eq_stdBallMass_normShift hd hσ hρ μ (superlevelRadius_pos hσ hρ μ hb.1 hb.2.1).le,
          stdBallMass_eq_smooth hd _ (superlevelRadius_pos hσ hρ μ hb.1 hb.2.1).le]
      rw [heq]
      exact (contDiff_stdBallMassSmooth hd).continuous.comp ((continuous_normShift d σ ρ).prodMk hR_cont)
    have hQ_cont : Continuous (fun μ : Fin d → ℝ =>
        (targetMeasure d μ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ (k + 1)))).toReal) := by
      have heq : (fun μ : Fin d → ℝ =>
          (targetMeasure d μ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ (k + 1)))).toReal) =
          fun μ => stdBallMassSmooth d
            (normShift σ ρ μ / Real.sqrt (1 + snrRatio σ ρ),
              Real.sqrt (1 + snrRatio σ ρ) * superlevelRadius d σ ρ μ (agrsLevel d σ ρ μ (k + 1))) := by
        ext μ
        have hb := hpart2.2 (k + 1) μ 0 (fun _ => 1) (by omega) (by
          simp only [normSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, Finset.sum_const_zero, one_pow, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]; exact_mod_cast hd)
        have hRnn : 0 ≤ superlevelRadius d σ ρ μ (agrsLevel d σ ρ μ (k + 1)) :=
          (superlevelRadius_pos hσ hρ μ hb.1 hb.2.1).le
        rw [superlevelSet_eq_closedBallE hσ hρ μ hb.1 hb.2.1.le,
          targetMeasure_closedBallE_eq_stdBallMass hd hσ hρ μ hRnn,
          stdBallMass_eq_smooth hd _ (mul_nonneg h1lam.le hRnn)]
      rw [heq]
      exact (contDiff_stdBallMassSmooth hd).continuous.comp
        (((continuous_normShift d σ ρ).div_const _).prodMk (continuous_const.mul hR_cont))
    refine ⟨hLk, ?_⟩
    change Continuous (fun μ => (targetMeasure d μ ρ
        (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ (k + 1)))).toReal -
      agrsLevel d σ ρ μ (k + 1) *
        (proposalMeasure d σ ρ (superlevelSet d σ ρ μ (agrsLevel d σ ρ μ (k + 1)))).toReal)
    exact hQ_cont.sub (hLk.mul hP_cont)

/-! ### Theorem 1(3): Explicit Nested Spherical Equal-Mass Bounds `Bball` -/

/-- **Theorem 1(3):** Explicit nested spherical equal-mass bounds `Bball` in every `d ≥ 1`. -/
theorem theorem_1_part3 {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    ∃ (Rtilde : (Fin d → ℝ) → ℕ → ℝ) (Bball : (Fin d → ℝ) → ℕ → Set (Fin d → ℝ)),
      IsBorelFamily d Bball ∧
      (∀ k : ℕ, 2 ≤ k → Continuous (fun μ => Rtilde μ k)) ∧
      ∀ μ : Fin d → ℝ,
        Bball μ 1 = Set.univ ∧
        IsCoveringEqualMass d σ ρ μ (Bball μ) ∧
        (∀ j : ℕ, 1 ≤ j →
          0 < Rtilde μ (j + 1) ∧
          Bball μ (j + 1) = closedBallE (modeCenter σ ρ μ) (Rtilde μ (j + 1)) ∧
          (∀ R : ℝ, 0 < R →
            (proposalMeasure d σ ρ (closedBallE (modeCenter σ ρ μ) R)).toReal = refMass d σ ρ j →
            R = Rtilde μ (j + 1))) ∧
        (∀ j : ℕ, Bball μ (j + 2) ⊂ Bball μ (j + 1)) ∧
        (μ ≠ 0 → ∀ j : ℕ, 1 ≤ j →
          superlevelSet d σ ρ μ (agrsLevel d σ ρ μ j) ⊂ Bball μ (j + 1)) := by
  have hsP : 0 < proposalStd σ ρ := proposalStd_pos hσ hρ
  have href := refSeq_strict_mono hd hσ hρ
  have hpart2 := theorem_1_part2 hd hσ hρ
  let Rtilde : (Fin d → ℝ) → ℕ → ℝ := fun μ k =>
    if k ≤ 1 then 0 else proposalStd σ ρ * radiusInv d σ ρ μ (refMass d σ ρ (k - 1))
  let Bball : (Fin d → ℝ) → ℕ → Set (Fin d → ℝ) := fun μ k =>
    if k ≤ 1 then Set.univ else closedBallE (modeCenter σ ρ μ) (Rtilde μ k)
  have hw_ioo : ∀ j : ℕ, 1 ≤ j → refMass d σ ρ j ∈ Ioo (0 : ℝ) 1 := by
    intro j hj
    cases j with
    | zero => omega
    | succ m =>
      have hm := href m
      have h0 : refMass d σ ρ 0 = 1 := by
        unfold refMass refLevel
        rw [superlevelSet_zero d hσ hρ 0, measure_univ, ENNReal.toReal_one]
      have hlt1 : refMass d σ ρ (m + 1) < 1 := by
        induction m with
        | zero => linarith [hm.2.2.2.2.2.2.1, h0]
        | succ m' ihm =>
          exact lt_trans (href (m' + 1)).2.2.2.2.2.2.1 (ihm (by omega) (href m'))
      exact ⟨hm.2.2.2.2.2.1, hlt1⟩
  have hRtilde_cont : ∀ k : ℕ, 2 ≤ k → Continuous (fun μ => Rtilde μ k) := by
    intro k hk
    have hnot : ¬(k ≤ 1) := by omega
    have heq : (fun μ => Rtilde μ k) = fun μ =>
        proposalStd σ ρ * stdBallRadius d (normShift σ ρ μ) (refMass d σ ρ (k - 1)) := by
      ext μ
      simp only [Rtilde, hnot, ↓reduceIte, radiusInv_eq_stdBallRadius_normShift hd hσ hρ μ]
    rw [heq]
    have hrad_cont : Continuous (fun a : ℝ => stdBallRadius d a (refMass d σ ρ (k - 1))) :=
      continuous_iff_continuousAt.mpr fun a =>
        ContinuousAt.comp (g := fun p : ℝ × ℝ => stdBallRadius d p.1 p.2)
          (f := fun x : ℝ => (x, refMass d σ ρ (k - 1)))
          (contDiffAt_stdBallRadius_twoVar hd a (hw_ioo (k - 1) (by omega))).continuousAt
          (continuousAt_id.prodMk continuousAt_const)
    exact continuous_const.mul (hrad_cont.comp (continuous_normShift d σ ρ))
  have hBorel : IsBorelFamily d Bball := by
    intro j
    cases j with
    | zero =>
      have : { p : (Fin d → ℝ) × (Fin d → ℝ) | p.2 ∈ Bball p.1 1 } = Set.univ := by
        ext p; simp [Bball]
      rw [this]; exact MeasurableSet.univ
    | succ m =>
      have hset : { p : (Fin d → ℝ) × (Fin d → ℝ) | p.2 ∈ Bball p.1 (m + 2) } =
          { p : (Fin d → ℝ) × (Fin d → ℝ) |
            normSq (p.2 - modeCenter σ ρ p.1) ≤ (Rtilde p.1 (m + 2)) ^ 2 } := by
        ext p; simp [Bball, closedBallE]
      rw [hset]
      have hmc : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
          normSq (p.2 - modeCenter σ ρ p.1)) := by
        unfold normSq modeCenter; fun_prop
      exact (isClosed_le hmc ((hRtilde_cont (m + 2) (by omega)).comp continuous_fst |>.pow 2)).measurableSet
  refine ⟨Rtilde, Bball, hBorel, hRtilde_cont, fun μ => ?_⟩
  have hB1 : Bball μ 1 = Set.univ := by simp [Bball]
  have hR_props : ∀ j : ℕ, 1 ≤ j →
      0 < Rtilde μ (j + 1) ∧
      Bball μ (j + 1) = closedBallE (modeCenter σ ρ μ) (Rtilde μ (j + 1)) ∧
      (∀ R : ℝ, 0 < R →
        (proposalMeasure d σ ρ (closedBallE (modeCenter σ ρ μ) R)).toReal = refMass d σ ρ j →
        R = Rtilde μ (j + 1)) := by
    intro j hj
    have hnot : ¬(j + 1 ≤ 1) := by omega
    have hReq : Rtilde μ (j + 1) = proposalStd σ ρ * radiusInv d σ ρ μ (refMass d σ ρ j) := by
      simp [Rtilde, hnot]
    have hRpos : 0 < Rtilde μ (j + 1) := by
      rw [hReq]; exact mul_pos hsP (radiusInv_pos hd hσ hρ μ (hw_ioo j hj))
    have hBeq : Bball μ (j + 1) = closedBallE (modeCenter σ ρ μ) (Rtilde μ (j + 1)) := by
      simp [Bball, hnot]
    refine ⟨hRpos, hBeq, fun R hR hmass => ?_⟩
    have hbm : ballMass d σ ρ μ (R / proposalStd σ ρ) = refMass d σ ρ j := by
      unfold ballMass
      rwa [mul_div_cancel₀ R hsP.ne']
    have hrad : R / proposalStd σ ρ = radiusInv d σ ρ μ (refMass d σ ρ j) := by
      rw [← hbm, radiusInv_ballMass hd hσ hρ μ (div_nonneg hR.le hsP.le)]
    rw [hReq, ← hrad, mul_div_cancel₀ R hsP.ne']
  have hCov : IsCoveringEqualMass d σ ρ μ (Bball μ) := by
    intro j
    cases j with
    | zero =>
      have hw0 : refMass d σ ρ 0 = 1 := by
        unfold refMass refLevel
        rw [superlevelSet_zero d hσ hρ 0, measure_univ, ENNReal.toReal_one]
      refine ⟨by rw [hB1]; exact MeasurableSet.univ, by rw [hB1, measure_univ, ENNReal.toReal_one, hw0],
        by rw [hB1]; exact subset_univ _⟩
    | succ m =>
      have hrp := hR_props (m + 1) (by omega)
      have hnot : ¬(m + 2 ≤ 1) := by omega
      have hReq : Rtilde μ (m + 2) = proposalStd σ ρ * radiusInv d σ ρ μ (refMass d σ ρ (m + 1)) := by
        simp [Rtilde, hnot]
      refine ⟨?_, ?_, ?_⟩
      · rw [hrp.2.1]
        exact (isClosed_le (by unfold normSq; fun_prop) continuous_const).measurableSet
      · rw [hrp.2.1, hReq]
        exact ballMass_radiusInv hd hσ hρ μ (hw_ioo (m + 1) (by omega))
      · have hμ_lt : normSq μ < normSq (fun i : Fin d => |μ i| + 1) := by
          unfold normSq
          refine Finset.sum_lt_sum (fun i _ => ?_) ⟨⟨0, hd⟩, Finset.mem_univ _, ?_⟩
          · nlinarith [sq_abs (μ i), abs_nonneg (μ i)]
          · nlinarith [sq_abs (μ ⟨0, hd⟩), abs_nonneg (μ ⟨0, hd⟩)]
        have h2 := hpart2.2 (m + 1) μ μ (fun i => |μ i| + 1) (by omega) hμ_lt
        have hu_le : ballMass d σ ρ μ (superlevelRadius d σ ρ μ (agrsLevel d σ ρ μ (m + 1))) ≤
            refMass d σ ρ (m + 1) := by
          rw [← proposalMeasure_superlevelSet_eq_ballMass hσ hρ μ h2.1 h2.2.1.le]
          exact h2.2.2.2.2.2
        have hRle : superlevelRadius d σ ρ μ (agrsLevel d σ ρ μ (m + 1)) ≤
            radiusInv d σ ρ μ (refMass d σ ρ (m + 1)) := by
          have h1 := (ballMass_strictMonoOn hd hσ hρ μ).le_iff_le
            (superlevelRadius_pos hσ hρ μ h2.1 h2.2.1).le
            (radiusInv_pos hd hσ hρ μ (hw_ioo (m + 1) (by omega))).le
          rw [ballMass_radiusInv hd hσ hρ μ (hw_ioo (m + 1) (by omega))] at h1
          exact h1.mp hu_le
        rw [superlevelSet_eq_closedBallE hσ hρ μ h2.1 h2.2.1.le, hrp.2.1, hReq]
        intro x hx
        simp only [closedBallE, Set.mem_ofPred_eq] at hx ⊢
        have hmul : proposalStd σ ρ * superlevelRadius d σ ρ μ (agrsLevel d σ ρ μ (m + 1)) ≤
            proposalStd σ ρ * radiusInv d σ ρ μ (refMass d σ ρ (m + 1)) :=
          mul_le_mul_of_nonneg_left hRle hsP.le
        have hnn : 0 ≤ proposalStd σ ρ * superlevelRadius d σ ρ μ (agrsLevel d σ ρ μ (m + 1)) :=
          mul_nonneg hsP.le (superlevelRadius_pos hσ hρ μ h2.1 h2.2.1).le
        nlinarith
  have hnest : ∀ j : ℕ, Bball μ (j + 2) ⊂ Bball μ (j + 1) := by
    intro j
    cases j with
    | zero =>
      rw [hB1, (hR_props 1 le_rfl).2.1]
      refine ⟨subset_univ _, fun h => ?_⟩
      let x : Fin d → ℝ := fun i =>
        modeCenter σ ρ μ i + if i.1 = 0 then Rtilde μ 2 + 1 else 0
      have hx_in : x ∈ closedBallE (modeCenter σ ρ μ) (Rtilde μ 2) := h (mem_univ x)
      simp only [closedBallE, Set.mem_ofPred_eq, normSq, Pi.sub_apply] at hx_in
      have hsingle : (Rtilde μ 2 + 1) ^ 2 ≤
          ∑ i : Fin d, (x i - modeCenter σ ρ μ i) ^ 2 := by
        have := Finset.single_le_sum (f := fun i : Fin d => (x i - modeCenter σ ρ μ i) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨0, hd⟩ : Fin d))
        simpa [x] using this
      nlinarith [(hR_props 1 le_rfl).1]
    | succ m =>
      have hr1 := hR_props (m + 1) (by omega)
      have hr2 := hR_props (m + 2) (by omega)
      rw [hr1.2.1, hr2.2.1]
      have hRlt : Rtilde μ (m + 3) < Rtilde μ (m + 2) := by
        have hn1 : ¬(m + 2 ≤ 1) := by omega
        have hn2 : ¬(m + 3 ≤ 1) := by omega
        simp only [Rtilde, hn1, hn2, ↓reduceIte]
        exact mul_lt_mul_of_pos_left
          (radiusInv_strictMonoOn hd hσ hρ μ (hw_ioo (m + 2) (by omega))
            (hw_ioo (m + 1) (by omega)) (href (m + 1)).2.2.2.2.2.2.1) hsP
      refine ⟨fun x hx => ?_, fun h => ?_⟩
      · simp only [closedBallE, Set.mem_ofPred_eq] at hx ⊢
        nlinarith [hr1.1, hr2.1]
      · let x : Fin d → ℝ := fun i =>
          modeCenter σ ρ μ i + if i.1 = 0 then Rtilde μ (m + 2) else 0
        have hx1 : x ∈ closedBallE (modeCenter σ ρ μ) (Rtilde μ (m + 2)) := by
          simp only [closedBallE, Set.mem_ofPred_eq, normSq, Pi.sub_apply]
          have hsum : ∑ i : Fin d, (x i - modeCenter σ ρ μ i) ^ 2 = (Rtilde μ (m + 2)) ^ 2 := by
            rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
            · simp [x]
            · intro i _ hi
              have hne : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
              simp [x, hne]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          rw [hsum]
        have hx2 := h hx1
        simp only [closedBallE, Set.mem_ofPred_eq, normSq, Pi.sub_apply] at hx2
        have hsingle : (Rtilde μ (m + 2)) ^ 2 ≤
            ∑ i : Fin d, (x i - modeCenter σ ρ μ i) ^ 2 := by
          have := Finset.single_le_sum (f := fun i : Fin d => (x i - modeCenter σ ρ μ i) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨0, hd⟩ : Fin d))
          simpa [x] using this
        nlinarith [hr1.1, hr2.1]
  have hstrict_cov : μ ≠ 0 → ∀ j : ℕ, 1 ≤ j →
      superlevelSet d σ ρ μ (agrsLevel d σ ρ μ j) ⊂ Bball μ (j + 1) := by
    intro hμ0 j hj
    have hnorm_pos : normSq (0 : Fin d → ℝ) < normSq μ := by
      simp only [normSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Finset.sum_const_zero]
      have hex : ∃ i : Fin d, μ i ≠ 0 := by
        by_contra hall; push Not at hall; exact hμ0 (funext hall)
      rcases hex with ⟨i, hi⟩
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
        (Finset.single_le_sum (fun m _ => sq_nonneg (μ m)) (Finset.mem_univ i))
    have h2 := hpart2.2 j μ 0 μ hj hnorm_pos
    have hrj := hR_props j hj
    have hnot : ¬(j + 1 ≤ 1) := by omega
    have hReq : Rtilde μ (j + 1) = proposalStd σ ρ * radiusInv d σ ρ μ (refMass d σ ρ j) := by
      simp [Rtilde, hnot]
    have hu_lt : ballMass d σ ρ μ (superlevelRadius d σ ρ μ (agrsLevel d σ ρ μ j)) <
        refMass d σ ρ j := by
      rw [← proposalMeasure_superlevelSet_eq_ballMass hσ hρ μ h2.1 h2.2.1.le]
      exact lt_of_lt_of_le h2.2.2.2.2.1 h2.2.2.2.2.2
    have hRlt : proposalStd σ ρ * superlevelRadius d σ ρ μ (agrsLevel d σ ρ μ j) <
        Rtilde μ (j + 1) := by
      rw [hReq]
      have hlt_rad : superlevelRadius d σ ρ μ (agrsLevel d σ ρ μ j) <
          radiusInv d σ ρ μ (refMass d σ ρ j) := by
        have h1 := (ballMass_strictMonoOn hd hσ hρ μ).lt_iff_lt
          (superlevelRadius_pos hσ hρ μ h2.1 h2.2.1).le
          (radiusInv_pos hd hσ hρ μ (hw_ioo j hj)).le
        rw [ballMass_radiusInv hd hσ hρ μ (hw_ioo j hj)] at h1
        exact h1.mp hu_lt
      exact mul_lt_mul_of_pos_left hlt_rad hsP
    rw [superlevelSet_eq_closedBallE hσ hρ μ h2.1 h2.2.1.le, hrj.2.1]
    refine ⟨(hCov j).2.2 |> fun h => by
        rwa [superlevelSet_eq_closedBallE hσ hρ μ h2.1 h2.2.1.le, hrj.2.1] at h, fun h => ?_⟩
    let x : Fin d → ℝ := fun i =>
      modeCenter σ ρ μ i + if i.1 = 0 then Rtilde μ (j + 1) else 0
    have hx_in : x ∈ closedBallE (modeCenter σ ρ μ) (Rtilde μ (j + 1)) := by
      simp only [closedBallE, Set.mem_ofPred_eq, normSq, Pi.sub_apply]
      have hsum : ∑ i : Fin d, (x i - modeCenter σ ρ μ i) ^ 2 = (Rtilde μ (j + 1)) ^ 2 := by
        rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
        · simp [x]
        · intro i _ hi
          have hne : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
          simp [x, hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hsum]
    have hx2 := h hx_in
    simp only [closedBallE, Set.mem_ofPred_eq, normSq, Pi.sub_apply] at hx2
    have hsingle : (Rtilde μ (j + 1)) ^ 2 ≤ ∑ i : Fin d, (x i - modeCenter σ ρ μ i) ^ 2 := by
      have := Finset.single_le_sum (f := fun i : Fin d => (x i - modeCenter σ ρ μ i) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨0, hd⟩ : Fin d))
      simpa [x] using this
    have hnn : 0 ≤ proposalStd σ ρ * superlevelRadius d σ ρ μ (agrsLevel d σ ρ μ j) :=
      mul_nonneg hsP.le (superlevelRadius_pos hσ hρ μ h2.1 h2.2.1).le
    nlinarith [hrj.1]
  exact ⟨hB1, hCov, hR_props, hnest, hstrict_cov⟩

/-! ### Theorem 1(4): 1D Proposal CDF and Explicit Midpoint Shifted-CDF Bounds `Bcdf` -/

lemma proposalCDF1D_eq_gaussianReal {σ ρ : ℝ} (x : ℝ) :
    proposalCDF1D σ ρ x = (gaussianReal 0 (proposalVar σ ρ) (Iic x)).toReal := rfl

lemma proposalCDF1D_continuous {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    Continuous (proposalCDF1D σ ρ) := by
  have hv : proposalVar σ ρ ≠ 0 := proposalVar_ne_zero hσ hρ
  have hpdf_int : Integrable (gaussianPDFReal 0 (proposalVar σ ρ)) :=
    integrable_gaussianPDFReal 0 (proposalVar σ ρ)
  have hpdf_cont : Continuous (gaussianPDFReal 0 (proposalVar σ ρ)) := by
    unfold gaussianPDFReal; fun_prop
  have heq : proposalCDF1D σ ρ = fun x =>
      proposalCDF1D σ ρ 0 + ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 (proposalVar σ ρ) t := by
    ext x
    have h1 : ∀ y : ℝ, proposalCDF1D σ ρ y =
        ∫ t in Iic y, gaussianPDFReal 0 (proposalVar σ ρ) t := by
      intro y
      rw [proposalCDF1D_eq_gaussianReal, gaussianReal_of_var_ne_zero 0 hv,
        withDensity_apply _ measurableSet_Iic]
      simp only [gaussianPDF]
      rw [← ofReal_integral_eq_lintegral_ofReal hpdf_int.integrableOn
          (ae_of_all _ fun _ => gaussianPDFReal_nonneg _ _ _),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun _ _ => gaussianPDFReal_nonneg _ _ _)]
    rw [h1 x, h1 0]
    rcases le_total 0 x with hx | hx
    · rw [intervalIntegral.integral_of_le hx, ← setIntegral_union (s := Iic 0) (t := Ioc 0 x)
        (Set.Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc hpdf_int.integrableOn hpdf_int.integrableOn,
        Iic_union_Ioc_eq_Iic hx]
    · rw [intervalIntegral.integral_of_ge hx, ← sub_eq_add_neg]
      have hu : Iic x ∪ Ioc x 0 = Iic 0 := Iic_union_Ioc_eq_Iic hx
      have hsp := setIntegral_union (s := Iic x) (t := Ioc x 0) (Set.Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc (f := gaussianPDFReal 0 (proposalVar σ ρ))
        hpdf_int.integrableOn hpdf_int.integrableOn
      rw [hu] at hsp
      linarith
  rw [heq]
  exact continuous_const.add (intervalIntegral.continuous_primitive (fun a b => hpdf_cont.intervalIntegrable a b) 0)

lemma proposalCDF1D_strictMono {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    StrictMono (proposalCDF1D σ ρ) := by
  have hv : proposalVar σ ρ ≠ 0 := proposalVar_ne_zero hσ hρ
  have hpdf_int : Integrable (gaussianPDFReal 0 (proposalVar σ ρ)) :=
    integrable_gaussianPDFReal 0 (proposalVar σ ρ)
  have hpdf_cont : Continuous (gaussianPDFReal 0 (proposalVar σ ρ)) := by
    unfold gaussianPDFReal; fun_prop
  intro a b hab
  have h1 : ∀ y : ℝ, proposalCDF1D σ ρ y =
      ∫ t in Iic y, gaussianPDFReal 0 (proposalVar σ ρ) t := by
    intro y
    rw [proposalCDF1D_eq_gaussianReal, gaussianReal_of_var_ne_zero 0 hv,
      withDensity_apply _ measurableSet_Iic]
    simp only [gaussianPDF]
    rw [← ofReal_integral_eq_lintegral_ofReal hpdf_int.integrableOn
        (ae_of_all _ fun _ => gaussianPDFReal_nonneg _ _ _),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun _ _ => gaussianPDFReal_nonneg _ _ _)]
  rw [h1 a, h1 b, ← Iic_union_Ioc_eq_Iic hab.le,
    setIntegral_union (s := Iic a) (t := Ioc a b) (Set.Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc hpdf_int.integrableOn hpdf_int.integrableOn]
  have hpos_int : 0 < ∫ t in Ioc a b, gaussianPDFReal 0 (proposalVar σ ρ) t := by
    have hm : ∃ c ∈ Icc a b, ∀ t ∈ Icc a b,
        gaussianPDFReal 0 (proposalVar σ ρ) c ≤ gaussianPDFReal 0 (proposalVar σ ρ) t :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hpdf_cont.continuousOn
    rcases hm with ⟨c, _, hc⟩
    have hc_pos : 0 < gaussianPDFReal 0 (proposalVar σ ρ) c := by
      unfold gaussianPDFReal
      have hv_pos : (0 : ℝ) < (proposalVar σ ρ : ℝ) := by
        change (0 : ℝ) < σ ^ 2 + ρ ^ 2; positivity
      positivity
    rw [← integral_Icc_eq_integral_Ioc]
    have hle : ∫ _t in Icc a b, gaussianPDFReal 0 (proposalVar σ ρ) c ≤
        ∫ t in Icc a b, gaussianPDFReal 0 (proposalVar σ ρ) t :=
      setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        hpdf_int.integrableOn measurableSet_Icc hc
    rw [setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul] at hle
    linarith [mul_pos (sub_pos.mpr hab) hc_pos]
  linarith

lemma proposalCDF1D_mem_Ioo {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (x : ℝ) :
    proposalCDF1D σ ρ x ∈ Ioo (0 : ℝ) 1 := by
  have hsm := proposalCDF1D_strictMono hσ hρ
  have h0 : 0 ≤ proposalCDF1D σ ρ (x - 1) := ENNReal.toReal_nonneg
  have h1 : proposalCDF1D σ ρ (x + 1) ≤ 1 := by
    rw [proposalCDF1D_eq_gaussianReal]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  exact ⟨lt_of_le_of_lt h0 (hsm (by linarith)), lt_of_lt_of_le (hsm (by linarith)) h1⟩

lemma proposalCDF1D_tendsto_atTop {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    Tendsto (proposalCDF1D σ ρ) atTop (nhds 1) := by
  have hmono : Monotone fun n : ℕ => Iic (n : ℝ) := fun m n hmn _ hx =>
    le_trans hx (by exact_mod_cast hmn)
  have hunion : ⋃ n : ℕ, Iic (n : ℝ) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge x; exact ⟨n, hn⟩
  have ht_nat := tendsto_measure_iUnion_atTop (μ := gaussianReal 0 (proposalVar σ ρ)) hmono
  rw [hunion, measure_univ] at ht_nat
  have ht_real : Tendsto (fun n : ℕ => proposalCDF1D σ ρ (n : ℝ)) atTop (nhds 1) :=
    (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp ht_nat
  rw [Metric.tendsto_atTop] at ht_real ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ht_real ε hε
  refine ⟨(N : ℝ), fun x hx => ?_⟩
  have hle1 : proposalCDF1D σ ρ x ≤ 1 := (proposalCDF1D_mem_Ioo hσ hρ x).2.le
  have hgeN : proposalCDF1D σ ρ (N : ℝ) ≤ proposalCDF1D σ ρ x :=
    (proposalCDF1D_strictMono hσ hρ).monotone hx
  have hNd : |proposalCDF1D σ ρ (N : ℝ) - 1| < ε := by simpa [Real.dist_eq] using hN N le_rfl
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1)]
  rw [abs_of_nonpos (sub_nonpos.mpr (proposalCDF1D_mem_Ioo hσ hρ N).2.le)] at hNd
  linarith

lemma proposalCDF1D_neg {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (x : ℝ) :
    proposalCDF1D σ ρ (-x) = 1 - proposalCDF1D σ ρ x := by
  have hv : proposalVar σ ρ ≠ 0 := proposalVar_ne_zero hσ hρ
  have hsym : (gaussianReal 0 (proposalVar σ ρ)).map (fun t : ℝ => -t) =
      gaussianReal 0 (proposalVar σ ρ) := by
    have h := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := proposalVar σ ρ) (-1 : ℝ)
    have hfn : (fun t : ℝ => (-1 : ℝ) * t) = (fun t : ℝ => -t) := by ext t; ring
    rw [hfn, mul_zero] at h
    convert h using 2
    ext; simp
  have hne : gaussianReal 0 (proposalVar σ ρ) {x} = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ (measurableSet_singleton x)]
    simp
  have h1 : gaussianReal 0 (proposalVar σ ρ) (Iic (-x)) =
      gaussianReal 0 (proposalVar σ ρ) (Ici x) := by
    conv_lhs => rw [← hsym]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1; ext t; simp
  have h2 : gaussianReal 0 (proposalVar σ ρ) (Ici x) =
      gaussianReal 0 (proposalVar σ ρ) (Ioi x) := by
    have heq : Ici x = Ioi x ∪ {x} := by ext t; simp [le_iff_lt_or_eq, or_comm]
    rw [heq, measure_union (s₁ := Ioi x) (s₂ := {x})
      (Set.disjoint_singleton_right.mpr (Set.notMem_Ioi.mpr le_rfl)) (measurableSet_singleton x),
      hne, add_zero]
  have h3 : gaussianReal 0 (proposalVar σ ρ) (Iic x) + gaussianReal 0 (proposalVar σ ρ) (Ioi x) = 1 := by
    rw [← measure_union (s₁ := Iic x) (s₂ := Ioi x) (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
      Iic_union_Ioi, measure_univ]
  rw [proposalCDF1D_eq_gaussianReal, h1, h2]
  have hsum := congrArg ENNReal.toReal h3
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hsum
  rw [proposalCDF1D_eq_gaussianReal]
  linarith

lemma proposalCDF1D_tendsto_atBot {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    Tendsto (proposalCDF1D σ ρ) atBot (nhds 0) := by
  have heq : proposalCDF1D σ ρ = fun x => 1 - proposalCDF1D σ ρ (-x) := by
    ext x; linarith [proposalCDF1D_neg hσ hρ x]
  rw [heq]
  have ht := (proposalCDF1D_tendsto_atTop hσ hρ).comp tendsto_neg_atBot_atTop
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht

lemma proposalCDF1D_surj_Ioo {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : ∃ x : ℝ, proposalCDF1D σ ρ x = u := by
  have htop := (proposalCDF1D_tendsto_atTop hσ hρ) (Ioi_mem_nhds hu.2)
  have hbot := (proposalCDF1D_tendsto_atBot hσ hρ) (Iio_mem_nhds hu.1)
  rcases Filter.eventually_atTop.mp htop with ⟨b, hb⟩
  rcases Filter.eventually_atBot.mp hbot with ⟨a, ha⟩
  let a' := min a b
  let b' := max a b
  have hmem : u ∈ Icc (proposalCDF1D σ ρ a') (proposalCDF1D σ ρ b') :=
    ⟨(ha a' (min_le_left a b)).le, (hb b' (le_max_right a b)).le⟩
  rcases intermediate_value_Icc (min_le_max : a' ≤ b') (proposalCDF1D_continuous hσ hρ).continuousOn hmem
    with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

lemma gaussianReal_Icc_eq_sub_cdf {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 (proposalVar σ ρ) (Icc a b)).toReal =
      proposalCDF1D σ ρ b - proposalCDF1D σ ρ a := by
  have hv : proposalVar σ ρ ≠ 0 := proposalVar_ne_zero hσ hρ
  have hsing : gaussianReal 0 (proposalVar σ ρ) {a} = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ (measurableSet_singleton a)]; simp
  have hcc : gaussianReal 0 (proposalVar σ ρ) (Icc a b) =
      gaussianReal 0 (proposalVar σ ρ) (Ioc a b) := by
    have heq : Icc a b = Ioc a b ∪ {a} := by
      ext t; simp only [mem_Icc, mem_union, mem_Ioc, mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨hlt, h2⟩
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨h1.le, h2⟩
        · exact ⟨le_rfl, hab⟩
    rw [heq, measure_union (Set.disjoint_singleton_right.mpr (fun h => lt_irrefl a h.1))
      (measurableSet_singleton a), hsing, add_zero]
  have hadd : gaussianReal 0 (proposalVar σ ρ) (Iic a) +
      gaussianReal 0 (proposalVar σ ρ) (Ioc a b) =
      gaussianReal 0 (proposalVar σ ρ) (Iic b) := by
    rw [← measure_union (s₁ := Iic a) (s₂ := Ioc a b) (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
      Iic_union_Ioc_eq_Iic hab]
  have hr := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hr
  rw [hcc, proposalCDF1D_eq_gaussianReal, proposalCDF1D_eq_gaussianReal]
  linarith

/-- **Theorem 1(4):** Explicit 1D midpoint shifted-CDF equal-mass nested bounds `Bcdf`. -/
theorem theorem_1_part4 {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    ∃ (c : (Fin 1 → ℝ) → ℕ → ℝ) (Bcdf : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ)),
      IsBorelFamily 1 Bcdf ∧
      (∀ j : ℕ, Continuous (fun μ => c μ (j + 1))) ∧
      ∀ μ : Fin 1 → ℝ,
        c μ 1 = 0 ∧
        (∀ j : ℕ, c 0 (j + 1) = 0) ∧
        (∀ j : ℕ, 1 ≤ j → ∀ y ∈ superlevelSet 1 σ ρ 0 (refLevel 1 σ ρ j),
          c μ (j + 1) + proposalCDF1D σ ρ (y 0) ∈ Ioo 0 1) ∧
        (∀ j : ℕ, Bcdf μ (j + 1) =
          shiftedCDFSet σ ρ (c μ (j + 1)) (superlevelSet 1 σ ρ 0 (refLevel 1 σ ρ j))) ∧
        IsCoveringEqualMass 1 σ ρ μ (Bcdf μ) ∧
        (∀ j : ℕ, Bcdf μ (j + 2) ⊆ Bcdf μ (j + 1)) := by
  have hsP : 0 < proposalStd σ ρ := proposalStd_pos hσ hρ
  have href := refSeq_strict_mono (d := 1) le_rfl hσ hρ
  have hpart2 := theorem_1_part2 (d := 1) le_rfl hσ hρ
  have hcont := continuous_agrsLevel_and_survival (d := 1) le_rfl hσ hρ
  have hcdf_cont := proposalCDF1D_continuous hσ hρ
  have hcdf_mono := proposalCDF1D_strictMono hσ hρ
  -- Helper: 1D proposalMeasure of {x | x 0 ∈ S} equals gaussianReal 0 v S
  have hmp1 : MeasurePreserving (fun x : Fin 1 → ℝ => x 0) (proposalMeasure 1 σ ρ)
      (gaussianReal 0 (proposalVar σ ρ)) := by
    rw [proposalMeasure_eq_pi]; exact measurePreserving_eval _ 0
  -- Superlevel interval endpoints p_j(μ) = Φ_P(ν_0 - s_P R_j^μ), q_j(μ) = Φ_P(ν_0 + s_P R_j^μ) (j ≥ 1)
  let rad : (Fin 1 → ℝ) → ℕ → ℝ := fun μ j =>
    proposalStd σ ρ * superlevelRadius 1 σ ρ μ (agrsLevel 1 σ ρ μ j)
  let pEnd : (Fin 1 → ℝ) → ℕ → ℝ := fun μ j => proposalCDF1D σ ρ (modeCenter σ ρ μ 0 - rad μ j)
  let qEnd : (Fin 1 → ℝ) → ℕ → ℝ := fun μ j => proposalCDF1D σ ρ (modeCenter σ ρ μ 0 + rad μ j)
  have hrad_pos : ∀ μ (j : ℕ), 1 ≤ j → 0 < rad μ j := by
    intro μ j hj
    have hb := hpart2.2 j μ 0 (fun _ => 1) hj (by simp [normSq])
    exact mul_pos hsP (superlevelRadius_pos hσ hρ μ hb.1 hb.2.1)
  have hrad_cont : ∀ j : ℕ, 1 ≤ j → Continuous (fun μ => rad μ j) := by
    intro j hj
    dsimp only [rad]; unfold superlevelRadius
    refine continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul (Continuous.log ?_ ?_)))
    · have hp : Continuous (fun μ : Fin 1 → ℝ => densityPeak 1 σ ρ μ) := by
        unfold densityPeak normSq; fun_prop
      exact hp.div (hcont j).1 fun μ => (hpart2.2 j μ 0 (fun _ => 1) hj (by simp [normSq])).1.ne'
    · intro μ
      have hb := hpart2.2 j μ 0 (fun _ => 1) hj (by simp [normSq])
      exact (div_pos (densityPeak_pos 1 hσ hρ μ) hb.1).ne'
  have hp_cont : ∀ j : ℕ, 1 ≤ j → Continuous (fun μ => pEnd μ j) := fun j hj =>
    hcdf_cont.comp (((by unfold modeCenter; fun_prop : Continuous fun μ : Fin 1 → ℝ => modeCenter σ ρ μ 0)).sub
      (hrad_cont j hj))
  have hq_cont : ∀ j : ℕ, 1 ≤ j → Continuous (fun μ => qEnd μ j) := fun j hj =>
    hcdf_cont.comp (((by unfold modeCenter; fun_prop : Continuous fun μ : Fin 1 → ℝ => modeCenter σ ρ μ 0)).add
      (hrad_cont j hj))
  have hsuper_1d : ∀ μ (j : ℕ), 1 ≤ j →
      superlevelSet 1 σ ρ μ (agrsLevel 1 σ ρ μ j) =
        { x : Fin 1 → ℝ | x 0 ∈ Icc (modeCenter σ ρ μ 0 - rad μ j) (modeCenter σ ρ μ 0 + rad μ j) } := by
    intro μ j hj
    have hb := hpart2.2 j μ 0 (fun _ => 1) hj (by simp [normSq])
    rw [superlevelSet_eq_closedBallE hσ hρ μ hb.1 hb.2.1.le]
    ext x
    simp only [closedBallE, Set.mem_ofPred_eq, normSq, Fin.sum_univ_one, Pi.sub_apply, mem_Icc]
    have hrnn : 0 ≤ rad μ j := (hrad_pos μ j hj).le
    rw [sq_le_sq, abs_of_nonneg hrnn, abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  have hqp_eq : ∀ μ (j : ℕ), 1 ≤ j →
      qEnd μ j - pEnd μ j =
        (proposalMeasure 1 σ ρ (superlevelSet 1 σ ρ μ (agrsLevel 1 σ ρ μ j))).toReal := by
    intro μ j hj
    rw [hsuper_1d μ j hj]
    have hpre : { x : Fin 1 → ℝ | x 0 ∈ Icc (modeCenter σ ρ μ 0 - rad μ j) (modeCenter σ ρ μ 0 + rad μ j) } =
        (fun x : Fin 1 → ℝ => x 0) ⁻¹' Icc (modeCenter σ ρ μ 0 - rad μ j) (modeCenter σ ρ μ 0 + rad μ j) := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Icc, hmp1.map_eq,
      gaussianReal_Icc_eq_sub_cdf hσ hρ (by linarith [hrad_pos μ j hj])]
  have hpq_zero : ∀ j : ℕ, 1 ≤ j →
      pEnd 0 j = (1 - refMass 1 σ ρ j) / 2 ∧ qEnd 0 j = (1 + refMass 1 σ ρ j) / 2 := by
    intro j hj
    have hdiff := hqp_eq 0 j hj
    simp only [refMass, refLevel_eq_agrsLevel_zero] at hdiff ⊢
    have hmc0 : modeCenter σ ρ (0 : Fin 1 → ℝ) 0 = 0 := by simp [modeCenter]
    have hsym : pEnd 0 j = 1 - qEnd 0 j := by
      dsimp only [pEnd, qEnd]
      rw [hmc0, zero_sub, zero_add, proposalCDF1D_neg hσ hρ]
    constructor <;> linarith
  have hp_lt_q : ∀ μ (j : ℕ), 1 ≤ j → pEnd μ j < qEnd μ j := fun μ j hj =>
    hcdf_mono (by linarith [hrad_pos μ j hj])
  have hp_mem : ∀ μ (j : ℕ), 1 ≤ j → pEnd μ j ∈ Ioo (0 : ℝ) 1 := fun μ j _ =>
    proposalCDF1D_mem_Ioo hσ hρ _
  have hq_mem : ∀ μ (j : ℕ), 1 ≤ j → qEnd μ j ∈ Ioo (0 : ℝ) 1 := fun μ j _ =>
    proposalCDF1D_mem_Ioo hσ hρ _
  have hlen_le : ∀ μ (j : ℕ), 1 ≤ j → qEnd μ j - pEnd μ j ≤ refMass 1 σ ρ j := by
    intro μ j hj
    rw [hqp_eq μ j hj]
    have hμ_lt : normSq μ < normSq (fun i : Fin 1 => |μ i| + 1) := by
      unfold normSq; simp only [Fin.sum_univ_one]; nlinarith [sq_abs (μ 0), abs_nonneg (μ 0)]
    exact (hpart2.2 j μ μ (fun i => |μ i| + 1) hj hμ_lt).2.2.2.2.2
  have hsuper_nest : ∀ μ (j : ℕ), 1 ≤ j →
      pEnd μ j < pEnd μ (j + 1) ∧ qEnd μ (j + 1) < qEnd μ j := by
    intro μ j hj
    have hL_lt : agrsLevel 1 σ ρ μ j < agrsLevel 1 σ ρ μ (j + 1) := by
      change agrsLevel 1 σ ρ μ j < agrsLevel 1 σ ρ μ j + agrsSurvival 1 σ ρ μ (j + 1) / refMass 1 σ ρ j
      have hS := (hpart2.2 j μ 0 (fun _ => 1) hj (by simp [normSq])).2.2.1
      have hw := (href j).2.2.2.1
      linarith [div_pos hS hw]
    have hb1 := hpart2.2 j μ 0 (fun _ => 1) hj (by simp [normSq])
    have hb2 := hpart2.2 (j + 1) μ 0 (fun _ => 1) (by omega) (by simp [normSq])
    have hRlt : rad μ (j + 1) < rad μ j := by
      dsimp only [rad]; unfold superlevelRadius
      have hlam : 0 < snrRatio σ ρ := snrRatio_pos hσ hρ
      have hrp : 0 < densityPeak 1 σ ρ μ := densityPeak_pos 1 hσ hρ μ
      have hdiv := div_lt_div_of_pos_left hrp hb1.1 hL_lt
      have hlog := Real.log_lt_log (div_pos hrp hb2.1) hdiv
      exact mul_lt_mul_of_pos_left
        (Real.sqrt_lt_sqrt (mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hb2.1).mpr hb2.2.1.le)))
          (mul_lt_mul_of_pos_left hlog (by positivity))) hsP
    exact ⟨hcdf_mono (by linarith), hcdf_mono (by linarith)⟩
  -- Midpoint recursion for ℓ(μ, k) (k ≥ 2):
  -- ℓ_2(μ) = (max(0, q_1(μ) - w_1) + min(p_1(μ), 1 - w_1)) / 2
  -- ℓ_{m+3}(μ) = (max(ℓ_{m+2}(μ), q_{m+2}(μ) - w_{m+2}) + min(p_{m+2}(μ), ℓ_{m+2}(μ) + w_{m+1} - w_{m+2})) / 2
  let ell : (Fin 1 → ℝ) → ℕ → ℝ := fun μ =>
    Nat.rec 0 fun n prev =>
      match n with
      | 0 => 0
      | 1 => (max 0 (qEnd μ 1 - refMass 1 σ ρ 1) + min (pEnd μ 1) (1 - refMass 1 σ ρ 1)) / 2
      | m + 2 =>
          (max prev (qEnd μ (m + 2) - refMass 1 σ ρ (m + 2)) +
            min (pEnd μ (m + 2)) (prev + refMass 1 σ ρ (m + 1) - refMass 1 σ ρ (m + 2))) / 2
  have hell_cont : ∀ j : ℕ, 1 ≤ j → Continuous (fun μ => ell μ (j + 1)) := by
    intro j hj
    cases j with
    | zero => omega
    | succ m =>
      induction m with
      | zero =>
        change Continuous fun μ =>
          (max 0 (qEnd μ 1 - refMass 1 σ ρ 1) + min (pEnd μ 1) (1 - refMass 1 σ ρ 1)) / 2
        exact ((continuous_const.max ((hq_cont 1 le_rfl).sub continuous_const)).add
          ((hp_cont 1 le_rfl).min continuous_const)).div_const 2
      | succ m ih =>
        have hprev := ih (by omega)
        change Continuous fun μ =>
          (max (ell μ (m + 2)) (qEnd μ (m + 2) - refMass 1 σ ρ (m + 2)) +
            min (pEnd μ (m + 2)) (ell μ (m + 2) + refMass 1 σ ρ (m + 1) - refMass 1 σ ρ (m + 2))) / 2
        exact ((hprev.max ((hq_cont (m + 2) (by omega)).sub continuous_const)).add
          ((hp_cont (m + 2) (by omega)).min ((hprev.add continuous_const).sub continuous_const))).div_const 2
  have hell_zero : ∀ j : ℕ, 1 ≤ j → ell 0 (j + 1) = (1 - refMass 1 σ ρ j) / 2 := by
    intro j hj
    cases j with
    | zero => omega
    | succ m =>
      induction m with
      | zero =>
        change (max 0 (qEnd 0 1 - refMass 1 σ ρ 1) + min (pEnd 0 1) (1 - refMass 1 σ ρ 1)) / 2 = _
        have h0 := hpq_zero 1 le_rfl
        have hw1_pos := (href 0).2.2.2.2.2.1
        have hw0 : refMass 1 σ ρ 0 = 1 := by
          unfold refMass refLevel; rw [superlevelSet_zero 1 hσ hρ 0, measure_univ, ENNReal.toReal_one]
        have hw1_lt1 : refMass 1 σ ρ 1 < 1 := by linarith [(href 0).2.2.2.2.2.2.1, hw0]
        rw [h0.1, h0.2,
          show (1 + refMass 1 σ ρ 1) / 2 - refMass 1 σ ρ 1 = (1 - refMass 1 σ ρ 1) / 2 by ring,
          max_eq_right (by linarith), min_eq_left (by linarith)]
        ring
      | succ m ih =>
        have hprev := ih (by omega)
        change (max (ell 0 (m + 2)) (qEnd 0 (m + 2) - refMass 1 σ ρ (m + 2)) +
          min (pEnd 0 (m + 2)) (ell 0 (m + 2) + refMass 1 σ ρ (m + 1) - refMass 1 σ ρ (m + 2))) / 2 = _
        have h0 := hpq_zero (m + 2) (by omega)
        have hdw : refMass 1 σ ρ (m + 2) < refMass 1 σ ρ (m + 1) := (href (m + 1)).2.2.2.2.2.2.1
        rw [hprev, h0.1, h0.2,
          show (1 + refMass 1 σ ρ (m + 2)) / 2 - refMass 1 σ ρ (m + 2) =
            (1 - refMass 1 σ ρ (m + 2)) / 2 by ring,
          show (1 - refMass 1 σ ρ (m + 1)) / 2 + refMass 1 σ ρ (m + 1) - refMass 1 σ ρ (m + 2) =
            (1 + refMass 1 σ ρ (m + 1)) / 2 - refMass 1 σ ρ (m + 2) by ring,
          max_eq_right (by linarith), min_eq_left (by linarith)]
        ring
  -- Key invariant for ell(μ, j + 1) (j ≥ 1):
  -- 0 < ell μ (j+1) ≤ pEnd μ j < qEnd μ j ≤ ell μ (j+1) + w_j < 1, AND nesting for j ≥ 2
  have hell_inv : ∀ μ (j : ℕ), 1 ≤ j →
      0 < ell μ (j + 1) ∧
      ell μ (j + 1) ≤ pEnd μ j ∧
      qEnd μ j ≤ ell μ (j + 1) + refMass 1 σ ρ j ∧
      ell μ (j + 1) + refMass 1 σ ρ j < 1 ∧
      (2 ≤ j → ell μ j ≤ ell μ (j + 1) ∧
        ell μ (j + 1) + refMass 1 σ ρ j ≤ ell μ j + refMass 1 σ ρ (j - 1)) := by
    intro μ j hj
    cases j with
    | zero => omega
    | succ m =>
      induction m with
      | zero =>
        simp only [Nat.zero_add]
        have he2 : ell μ (1 + 1) =
            (max 0 (qEnd μ 1 - refMass 1 σ ρ 1) + min (pEnd μ 1) (1 - refMass 1 σ ρ 1)) / 2 := rfl
        rw [he2]
        have hp := hp_mem μ 1 le_rfl
        have hq := hq_mem μ 1 le_rfl
        have hlen := hlen_le μ 1 le_rfl
        have hw0 : refMass 1 σ ρ 0 = 1 := by
          unfold refMass refLevel; rw [superlevelSet_zero 1 hσ hρ 0, measure_univ, ENNReal.toReal_one]
        have hw1_lt1 : refMass 1 σ ρ 1 < 1 := by linarith [(href 0).2.2.2.2.2.2.1, hw0]
        have hle_mm : max 0 (qEnd μ 1 - refMass 1 σ ρ 1) ≤ min (pEnd μ 1) (1 - refMass 1 σ ρ 1) :=
          max_le (le_min hp.1.le (by linarith)) (le_min (by linarith) (by linarith [hq.2]))
        have hmin_pos : 0 < min (pEnd μ 1) (1 - refMass 1 σ ρ 1) := lt_min hp.1 (by linarith)
        have hmax_lt : max 0 (qEnd μ 1 - refMass 1 σ ρ 1) < 1 - refMass 1 σ ρ 1 :=
          max_lt (by linarith) (by linarith [hq.2])
        refine ⟨by linarith [le_max_left 0 (qEnd μ 1 - refMass 1 σ ρ 1)],
          by linarith [min_le_left (pEnd μ 1) (1 - refMass 1 σ ρ 1)],
          by linarith [le_max_right 0 (qEnd μ 1 - refMass 1 σ ρ 1)],
          by linarith [min_le_right (pEnd μ 1) (1 - refMass 1 σ ρ 1)],
          fun h => absurd h (by omega)⟩
      | succ m ih =>
        have hprev := ih (by omega)
        have hnest := hsuper_nest μ (m + 1) (by omega)
        have hlen := hlen_le μ (m + 2) (by omega)
        have hdw : refMass 1 σ ρ (m + 2) < refMass 1 σ ρ (m + 1) := (href (m + 1)).2.2.2.2.2.2.1
        set L := ell μ (m + 2)
        set R := ell μ (m + 2) + refMass 1 σ ρ (m + 1)
        set A := max L (qEnd μ (m + 2) - refMass 1 σ ρ (m + 2))
        set B := min (pEnd μ (m + 2)) (R - refMass 1 σ ρ (m + 2))
        have hAB : A ≤ B := by
          refine max_le (le_min (by linarith [hprev.2.1, hnest.1]) (by linarith [hdw]))
            (le_min (by linarith) (by linarith [hprev.2.2.1, hnest.2]))
        have hL_le_A : L ≤ A := le_max_left _ _
        have hq_le_A : qEnd μ (m + 2) - refMass 1 σ ρ (m + 2) ≤ A := le_max_right _ _
        have hB_le_p : B ≤ pEnd μ (m + 2) := min_le_left _ _
        have hB_le_R : B ≤ R - refMass 1 σ ρ (m + 2) := min_le_right _ _
        have hell_eq : ell μ (m + 3) = (A + B) / 2 := rfl
        rw [hell_eq]
        refine ⟨by linarith [hprev.1], by linarith, by linarith,
          by linarith [hprev.2.2.2.1], fun _ => ⟨by linarith, by simp only [Nat.add_sub_cancel]; linarith⟩⟩
  have hwj_lt1_all : ∀ j : ℕ, 1 ≤ j → refMass 1 σ ρ j < 1 := by
    intro j hj
    have hw0 : refMass 1 σ ρ 0 = 1 := by
      unfold refMass refLevel; rw [superlevelSet_zero 1 hσ hρ 0, measure_univ, ENNReal.toReal_one]
    cases j with
    | zero => omega
    | succ m =>
      induction m with
      | zero => linarith [(href 0).2.2.2.2.2.2.1, hw0]
      | succ m' ihm => exact lt_trans (href (m' + 1)).2.2.2.2.2.2.1 (ihm (by omega))
  -- Define c and Bcdf
  let c : (Fin 1 → ℝ) → ℕ → ℝ := fun μ k =>
    if k ≤ 1 then 0 else ell μ k - (1 - refMass 1 σ ρ (k - 1)) / 2
  let Bcdf : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ) := fun μ k =>
    if k = 0 then Set.univ else shiftedCDFSet σ ρ (c μ k) (superlevelSet 1 σ ρ 0 (refLevel 1 σ ρ (k - 1)))
  -- Characterize Bcdf μ (j + 1) cleanly in terms of proposalCDF1D
  have hBcdf_eq : ∀ μ (j : ℕ), 1 ≤ j →
      Bcdf μ (j + 1) =
        { x : Fin 1 → ℝ | proposalCDF1D σ ρ (x 0) ∈ Icc (ell μ (j + 1)) (ell μ (j + 1) + refMass 1 σ ρ j) } := by
    intro μ j hj
    have hnot : ¬(j + 1 ≤ 1) := by omega
    have hceq : c μ (j + 1) = ell μ (j + 1) - (1 - refMass 1 σ ρ j) / 2 := by simp [c, hnot]
    have hB_def : Bcdf μ (j + 1) = shiftedCDFSet σ ρ (c μ (j + 1)) (superlevelSet 1 σ ρ 0 (refLevel 1 σ ρ j)) := by
      simp [Bcdf]
    rw [hB_def]
    have h0_img : ∀ y : Fin 1 → ℝ, y ∈ superlevelSet 1 σ ρ 0 (refLevel 1 σ ρ j) ↔
        proposalCDF1D σ ρ (y 0) ∈ Icc ((1 - refMass 1 σ ρ j) / 2) ((1 + refMass 1 σ ρ j) / 2) := by
      intro y
      rw [refLevel_eq_agrsLevel_zero, hsuper_1d 0 j hj]
      have hmc0 : modeCenter σ ρ (0 : Fin 1 → ℝ) 0 = 0 := by simp [modeCenter]
      have hpq0 := hpq_zero j hj
      dsimp only [pEnd, qEnd] at hpq0
      rw [hmc0] at hpq0 ⊢
      simp only [Set.mem_ofPred_eq, mem_Icc, ← hpq0.1, ← hpq0.2]
      exact ⟨fun h => ⟨hcdf_mono.monotone h.1, hcdf_mono.monotone h.2⟩,
        fun h => ⟨hcdf_mono.le_iff_le.mp h.1, hcdf_mono.le_iff_le.mp h.2⟩⟩
    ext x
    simp only [shiftedCDFSet, Set.mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨y, hy, heq⟩
      have hyc := (h0_img y).mp hy
      rw [heq, hceq]
      constructor <;> linarith [hyc.1, hyc.2]
    · intro hx
      let u0 : ℝ := proposalCDF1D σ ρ (x 0) - c μ (j + 1)
      have hu0_icc : u0 ∈ Icc ((1 - refMass 1 σ ρ j) / 2) ((1 + refMass 1 σ ρ j) / 2) := by
        dsimp only [u0]; rw [hceq]; constructor <;> linarith [hx.1, hx.2]
      have hwj_lt1 : refMass 1 σ ρ j < 1 := hwj_lt1_all j hj
      have hu0_ioo : u0 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu0_icc.1, hwj_lt1], by linarith [hu0_icc.2, hwj_lt1]⟩
      obtain ⟨y0, hy0⟩ := proposalCDF1D_surj_Ioo hσ hρ hu0_ioo
      refine ⟨fun _ => y0, (h0_img (fun _ => y0)).mpr (by simpa [hy0] using hu0_icc), ?_⟩
      dsimp only [u0] at hy0
      linarith
  have hBcdf_1 : ∀ μ, Bcdf μ 1 = Set.univ := by
    intro μ
    ext x
    simp only [Bcdf, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, shiftedCDFSet, Set.mem_ofPred_eq,
      mem_univ, iff_true]
    refine ⟨x, ?_, ?_⟩
    · simp [refLevel, superlevelSet_zero 1 hσ hρ 0]
    · simp [c]
  have hc_cont : ∀ j : ℕ, Continuous (fun μ => c μ (j + 1)) := by
    intro j
    cases j with
    | zero =>
      have : (fun μ => c μ (0 + 1)) = fun _ => 0 := by ext μ; simp [c]
      rw [this]; exact continuous_const
    | succ m =>
      have heq : (fun μ => c μ (m + 2)) = fun μ => ell μ (m + 2) - (1 - refMass 1 σ ρ (m + 1)) / 2 := by
        ext μ; simp [c]
      rw [heq]; exact (hell_cont (m + 1) (by omega)).sub continuous_const
  have hBorel : IsBorelFamily 1 Bcdf := by
    intro j
    cases j with
    | zero =>
      have : { p : (Fin 1 → ℝ) × (Fin 1 → ℝ) | p.2 ∈ Bcdf p.1 (0 + 1) } = Set.univ := by
        ext p; simp [hBcdf_1]
      rw [this]; exact MeasurableSet.univ
    | succ m =>
      have hset : { p : (Fin 1 → ℝ) × (Fin 1 → ℝ) | p.2 ∈ Bcdf p.1 (m + 2) } =
          { p : (Fin 1 → ℝ) × (Fin 1 → ℝ) | ell p.1 (m + 2) ≤ proposalCDF1D σ ρ (p.2 0) } ∩
          { p : (Fin 1 → ℝ) × (Fin 1 → ℝ) |
            proposalCDF1D σ ρ (p.2 0) ≤ ell p.1 (m + 2) + refMass 1 σ ρ (m + 1) } := by
        ext p; simp [hBcdf_eq p.1 (m + 1) (by omega), mem_Icc]
      rw [hset]
      have h1 : Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => ell p.1 (m + 2)) :=
        (hell_cont (m + 1) (by omega)).comp continuous_fst
      have h2 : Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => proposalCDF1D σ ρ (p.2 0)) :=
        hcdf_cont.comp ((continuous_apply 0).comp continuous_snd)
      exact ((isClosed_le h1 h2).measurableSet).inter
        ((isClosed_le h2 (h1.add continuous_const)).measurableSet)
  refine ⟨c, Bcdf, hBorel, hc_cont, fun μ => ?_⟩
  refine ⟨by simp [c], ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    cases j with
    | zero => simp [c]
    | succ m =>
      have hnot : ¬(m + 2 ≤ 1) := by omega
      simp [c, hnot, hell_zero (m + 1) (by omega)]
  · intro j hj y hy
    have hinv := hell_inv μ j hj
    have hnot : ¬(j + 1 ≤ 1) := by omega
    have hceq : c μ (j + 1) = ell μ (j + 1) - (1 - refMass 1 σ ρ j) / 2 := by simp [c, hnot]
    rw [refLevel_eq_agrsLevel_zero, hsuper_1d 0 j hj] at hy
    have hmc0 : modeCenter σ ρ (0 : Fin 1 → ℝ) 0 = 0 := by simp [modeCenter]
    have hpq0 := hpq_zero j hj
    dsimp only [pEnd, qEnd] at hpq0
    rw [hmc0] at hpq0 hy
    simp only [Set.mem_ofPred_eq, mem_Icc] at hy
    have hlo : (1 - refMass 1 σ ρ j) / 2 ≤ proposalCDF1D σ ρ (y 0) := by
      rw [← hpq0.1]; exact hcdf_mono.monotone hy.1
    have hhi : proposalCDF1D σ ρ (y 0) ≤ (1 + refMass 1 σ ρ j) / 2 := by
      rw [← hpq0.2]; exact hcdf_mono.monotone hy.2
    rw [hceq]
    exact ⟨by linarith [hinv.1], by linarith [hinv.2.2.2.1]⟩
  · intro j; simp [Bcdf]
  · intro j
    cases j with
    | zero =>
      have hw0 : refMass 1 σ ρ 0 = 1 := by
        unfold refMass refLevel; rw [superlevelSet_zero 1 hσ hρ 0, measure_univ, ENNReal.toReal_one]
      simp only [Nat.zero_add]
      exact ⟨by rw [hBcdf_1]; exact MeasurableSet.univ,
        by rw [hBcdf_1, measure_univ, ENNReal.toReal_one, hw0],
        by rw [hBcdf_1]; exact subset_univ _⟩
    | succ m =>
      have hinv := hell_inv μ (m + 1) (by omega)
      rw [hBcdf_eq μ (m + 1) (by omega)]
      obtain ⟨a, ha⟩ := proposalCDF1D_surj_Ioo hσ hρ
        ⟨hinv.1, lt_trans (by linarith [(href m).2.2.2.2.2.1]) hinv.2.2.2.1⟩
      obtain ⟨b, hb⟩ := proposalCDF1D_surj_Ioo hσ hρ
        ⟨by linarith [hinv.1, (href m).2.2.2.2.2.1], hinv.2.2.2.1⟩
      have hab : a ≤ b := hcdf_mono.le_iff_le.mp (by rw [ha, hb]; linarith [(href m).2.2.2.2.2.1])
      have hpre : { x : Fin 1 → ℝ | proposalCDF1D σ ρ (x 0) ∈
          Icc (ell μ (m + 2)) (ell μ (m + 2) + refMass 1 σ ρ (m + 1)) } =
          (fun x : Fin 1 → ℝ => x 0) ⁻¹' Icc a b := by
        ext x
        simp only [Set.mem_ofPred_eq, mem_Icc, mem_preimage]
        rw [← hb, ← ha]
        exact ⟨fun h => ⟨hcdf_mono.le_iff_le.mp h.1, hcdf_mono.le_iff_le.mp h.2⟩,
          fun h => ⟨hcdf_mono.monotone h.1, hcdf_mono.monotone h.2⟩⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [hpre]; exact measurableSet_Icc.preimage (measurable_pi_apply 0)
      · rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Icc, hmp1.map_eq,
          gaussianReal_Icc_eq_sub_cdf hσ hρ hab, ha, hb]
        ring
      · rw [hsuper_1d μ (m + 1) (by omega)]
        intro x hx
        simp only [Set.mem_ofPred_eq, mem_Icc] at hx ⊢
        exact ⟨le_trans hinv.2.1 (hcdf_mono.monotone hx.1),
          le_trans (hcdf_mono.monotone hx.2) hinv.2.2.1⟩
  · intro j
    cases j with
    | zero => simp only [Nat.zero_add]; rw [hBcdf_1]; exact subset_univ _
    | succ m =>
      rw [hBcdf_eq μ (m + 2) (by omega), hBcdf_eq μ (m + 1) (by omega)]
      have hinv := (hell_inv μ (m + 2) (by omega)).2.2.2.2 (by omega)
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub] at hinv
      intro x hx
      simp only [Set.mem_ofPred_eq, mem_Icc] at hx ⊢
      exact ⟨le_trans hinv.1 hx.1, le_trans hx.2 hinv.2⟩

end GaussianAGRS
