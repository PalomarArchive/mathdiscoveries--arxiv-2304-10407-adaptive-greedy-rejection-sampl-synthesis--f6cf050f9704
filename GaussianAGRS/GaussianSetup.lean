/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GaussianAGRS.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian Measure Setup, Radon–Nikodym Identity, KL Divergence, and Invariance

Establishes the probability-measure instances, exact Radon–Nikodym density
`targetMeasure = proposalMeasure.withDensity (ENNReal.ofReal ∘ densityRatio)`,
the closed-form KL divergence `klGauss_eq` and its Gaussian-prior average
`integral_klGauss_eq_mutualInfo`, and scale/orthogonal invariance reducing
`ballMass d σ ρ μ R` to the canonical normalized ball probability `stdBallMass d a R`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace GaussianAGRS

/-- Nonnegative proposal variance `σ² + ρ²` typed as `ℝ≥0`. -/
def proposalVar (σ ρ : ℝ) : ℝ≥0 :=
  ⟨σ ^ 2 + ρ ^ 2, add_nonneg (sq_nonneg σ) (sq_nonneg ρ)⟩

/-- Nonnegative target variance `ρ²` typed as `ℝ≥0`. -/
def targetVar (ρ : ℝ) : ℝ≥0 :=
  ⟨ρ ^ 2, sq_nonneg ρ⟩

/-- Nonnegative prior variance `σ²` typed as `ℝ≥0`. -/
def priorVar (σ : ℝ) : ℝ≥0 :=
  ⟨σ ^ 2, sq_nonneg σ⟩

lemma proposalMeasure_eq_pi (d : ℕ) (σ ρ : ℝ) :
    proposalMeasure d σ ρ = Measure.pi fun _ : Fin d => gaussianReal 0 (proposalVar σ ρ) :=
  rfl

lemma targetMeasure_eq_pi (d : ℕ) (μ : Fin d → ℝ) (ρ : ℝ) :
    targetMeasure d μ ρ = Measure.pi fun i : Fin d => gaussianReal (μ i) (targetVar ρ) :=
  rfl

lemma priorMeasure_eq_pi (d : ℕ) (σ : ℝ) :
    priorMeasure d σ = Measure.pi fun _ : Fin d => gaussianReal 0 (priorVar σ) :=
  rfl

lemma proposalVar_ne_zero {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) : proposalVar σ ρ ≠ 0 := by
  intro h
  have h0 : σ ^ 2 + ρ ^ 2 = 0 := congrArg NNReal.toReal h
  have hpos : 0 < σ ^ 2 + ρ ^ 2 := by positivity
  linarith

lemma targetVar_ne_zero {ρ : ℝ} (hρ : 0 < ρ) : targetVar ρ ≠ 0 := by
  intro h
  have h0 : ρ ^ 2 = 0 := congrArg NNReal.toReal h
  nlinarith

lemma priorVar_ne_zero {σ : ℝ} (hσ : 0 < σ) : priorVar σ ≠ 0 := by
  intro h
  have h0 : σ ^ 2 = 0 := congrArg NNReal.toReal h
  nlinarith

instance instIsProbabilityMeasureProposal (d : ℕ) (σ ρ : ℝ) :
    IsProbabilityMeasure (proposalMeasure d σ ρ) := by
  rw [proposalMeasure_eq_pi]
  infer_instance

instance instIsProbabilityMeasureTarget (d : ℕ) (μ : Fin d → ℝ) (ρ : ℝ) :
    IsProbabilityMeasure (targetMeasure d μ ρ) := by
  rw [targetMeasure_eq_pi]
  infer_instance

instance instIsProbabilityMeasurePrior (d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (priorMeasure d σ) := by
  rw [priorMeasure_eq_pi]
  infer_instance

instance instIsProbabilityMeasureStdGauss (d : ℕ) :
    IsProbabilityMeasure (stdGauss d) := by
  unfold stdGauss
  infer_instance

lemma normSq_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ normSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma normSq_zero {d : ℕ} : normSq (0 : Fin d → ℝ) = 0 := by
  simp [normSq]

lemma normSq_eq_zero_iff {d : ℕ} {x : Fin d → ℝ} : normSq x = 0 ↔ x = 0 := by
  unfold normSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h; ext i; exact sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
  · rintro rfl i _; simp

lemma normSq_pos_of_ne_zero {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) : 0 < normSq x :=
  lt_of_le_of_ne (normSq_nonneg x) (Ne.symm (mt normSq_eq_zero_iff.mp hx))

lemma normSq_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    normSq (fun i => c * x i) = c ^ 2 * normSq x := by
  simp only [normSq, mul_pow, Finset.mul_sum]

lemma normSq_e1 {d : ℕ} (hd : 1 ≤ d) (a : ℝ) :
    normSq (fun i : Fin d => if i.1 = 0 then a else 0) = a ^ 2 := by
  unfold normSq
  rw [Finset.sum_eq_single ⟨0, hd⟩]
  · simp
  · intro i _ hi
    have h0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma proposalStd_pos {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) : 0 < proposalStd σ ρ :=
  Real.sqrt_pos.mpr (by positivity)

lemma proposalStd_sq {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    (proposalStd σ ρ) ^ 2 = σ ^ 2 + ρ ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma snrRatio_pos {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) : 0 < snrRatio σ ρ :=
  div_pos (sq_pos_of_pos hσ) (sq_pos_of_pos hρ)

lemma noiseRatio_pos {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) : 0 < noiseRatio σ ρ :=
  div_pos hρ (proposalStd_pos hσ hρ)

lemma noiseRatio_sq {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    (noiseRatio σ ρ) ^ 2 = ρ ^ 2 / (σ ^ 2 + ρ ^ 2) := by
  rw [noiseRatio, div_pow, proposalStd_sq hσ hρ]

lemma noiseRatio_lt_one {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) : noiseRatio σ ρ < 1 := by
  rw [noiseRatio, div_lt_one (proposalStd_pos hσ hρ)]
  have h1 : ρ ^ 2 < σ ^ 2 + ρ ^ 2 := by nlinarith
  calc ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq hρ.le).symm
    _ < Real.sqrt (σ ^ 2 + ρ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg ρ) h1

lemma one_add_snrRatio {σ ρ : ℝ} (hρ : 0 < ρ) :
    1 + snrRatio σ ρ = (σ ^ 2 + ρ ^ 2) / ρ ^ 2 := by
  unfold snrRatio
  field_simp [hρ.ne']
  ring

lemma one_add_snrRatio_eq_inv_noiseRatio_sq {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    1 + snrRatio σ ρ = (noiseRatio σ ρ)⁻¹ ^ 2 := by
  rw [one_add_snrRatio hρ, inv_pow, noiseRatio_sq hσ hρ, inv_div]

lemma one_sub_noiseRatio_sq {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    1 - (noiseRatio σ ρ) ^ 2 = σ ^ 2 / (σ ^ 2 + ρ ^ 2) := by
  rw [noiseRatio_sq hσ hρ]
  have hv : σ ^ 2 + ρ ^ 2 ≠ 0 := by positivity
  field_simp [hv]
  ring

lemma densityPeak_pos (d : ℕ) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (μ : Fin d → ℝ) :
    0 < densityPeak d σ ρ μ := by
  unfold densityPeak
  have h1 : 0 < 1 + snrRatio σ ρ := by linarith [snrRatio_pos hσ hρ]
  exact mul_pos (Real.rpow_pos_of_pos h1 _) (Real.exp_pos _)

lemma densityRatio_pos {d : ℕ} {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (μ x : Fin d → ℝ) :
    0 < densityRatio σ ρ μ x :=
  mul_pos (densityPeak_pos d hσ hρ μ) (Real.exp_pos _)

lemma densityRatio_le_densityPeak {d : ℕ} {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (μ x : Fin d → ℝ) :
    densityRatio σ ρ μ x ≤ densityPeak d σ ρ μ := by
  unfold densityRatio
  have hden : 0 < 2 * (ρ ^ 2 * (σ ^ 2 + ρ ^ 2) / σ ^ 2) := by positivity
  have hexp : Real.exp (-normSq (x - modeCenter σ ρ μ) /
      (2 * (ρ ^ 2 * (σ ^ 2 + ρ ^ 2) / σ ^ 2))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (normSq_nonneg _)) hden.le
  nlinarith [densityPeak_pos d hσ hρ μ]

lemma densityRatio_eq_peak_iff {d : ℕ} {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (μ x : Fin d → ℝ) :
    densityRatio σ ρ μ x = densityPeak d σ ρ μ ↔ x = modeCenter σ ρ μ := by
  unfold densityRatio
  have hp : densityPeak d σ ρ μ ≠ 0 := (densityPeak_pos d hσ hρ μ).ne'
  have hden : 0 < 2 * (ρ ^ 2 * (σ ^ 2 + ρ ^ 2) / σ ^ 2) := by positivity
  constructor
  · intro h
    have hexp : Real.exp (-normSq (x - modeCenter σ ρ μ) /
        (2 * (ρ ^ 2 * (σ ^ 2 + ρ ^ 2) / σ ^ 2))) = 1 := by
      apply mul_left_cancel₀ hp
      simpa using h
    rw [Real.exp_eq_one_iff, div_eq_zero_iff] at hexp
    rcases hexp with hnum | hzero
    · have hn : normSq (x - modeCenter σ ρ μ) = 0 := neg_eq_zero.mp hnum
      exact sub_eq_zero.mp (normSq_eq_zero_iff.mp hn)
    · exact absurd hzero hden.ne'
  · rintro rfl
    simp [normSq_zero]

lemma densityRatio_continuous {d : ℕ} (σ ρ : ℝ) (μ : Fin d → ℝ) :
    Continuous (densityRatio σ ρ μ) := by
  unfold densityRatio normSq
  fun_prop

lemma densityRatio_measurable {d : ℕ} (σ ρ : ℝ) (μ : Fin d → ℝ) :
    Measurable (densityRatio σ ρ μ) :=
  (densityRatio_continuous σ ρ μ).measurable

lemma superlevelSet_isClosed {d : ℕ} (σ ρ : ℝ) (μ : Fin d → ℝ) (L : ℝ) :
    IsClosed (superlevelSet d σ ρ μ L) :=
  isClosed_le continuous_const (densityRatio_continuous σ ρ μ)

lemma superlevelSet_measurableSet {d : ℕ} (σ ρ : ℝ) (μ : Fin d → ℝ) (L : ℝ) :
    MeasurableSet (superlevelSet d σ ρ μ L) :=
  (superlevelSet_isClosed σ ρ μ L).measurableSet

lemma closedBallE_isClosed {d : ℕ} (c : Fin d → ℝ) (R : ℝ) :
    IsClosed (closedBallE c R) := by
  have hc : Continuous fun x : Fin d → ℝ => normSq (x - c) := by
    unfold normSq; fun_prop
  exact isClosed_le hc continuous_const

lemma closedBallE_measurableSet {d : ℕ} (c : Fin d → ℝ) (R : ℝ) :
    MeasurableSet (closedBallE c R) :=
  (closedBallE_isClosed c R).measurableSet

/-! ### Exact 1D and `d`-Dimensional Radon–Nikodym Identity -/

/-- Coordinatewise Gaussian density ratio factorization. -/
lemma gaussianPDFReal_ratio_1d {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (m x : ℝ) :
    gaussianPDFReal m (targetVar ρ) x =
      gaussianPDFReal 0 (proposalVar σ ρ) x *
        (Real.sqrt (1 + snrRatio σ ρ) * Real.exp (m ^ 2 / (2 * σ ^ 2)) *
          Real.exp (-(x - ((σ ^ 2 + ρ ^ 2) / σ ^ 2) * m) ^ 2 /
            (2 * (ρ ^ 2 * (σ ^ 2 + ρ ^ 2) / σ ^ 2)))) := by
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  change (Real.sqrt (2 * Real.pi * ρ ^ 2))⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * ρ ^ 2)) =
    ((Real.sqrt (2 * Real.pi * (σ ^ 2 + ρ ^ 2)))⁻¹ *
      Real.exp (-(x - 0) ^ 2 / (2 * (σ ^ 2 + ρ ^ 2)))) * _
  rw [sub_zero]
  have hv : 0 < σ ^ 2 + ρ ^ 2 := by positivity
  have h1 : 1 + snrRatio σ ρ = (σ ^ 2 + ρ ^ 2) / ρ ^ 2 := one_add_snrRatio hρ
  have hpref : (Real.sqrt (2 * Real.pi * ρ ^ 2))⁻¹ =
      (Real.sqrt (2 * Real.pi * (σ ^ 2 + ρ ^ 2)))⁻¹ * Real.sqrt (1 + snrRatio σ ρ) := by
    rw [h1, Real.sqrt_div hv.le, Real.sqrt_mul (by positivity) (σ ^ 2 + ρ ^ 2),
      Real.sqrt_mul (by positivity) (ρ ^ 2)]
    have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hvr : Real.sqrt (σ ^ 2 + ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    have hrr : Real.sqrt (ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sq_pos_of_pos hρ)).ne'
    field_simp [h2pi, hvr, hrr]
  have hexp_eq : -(x - m) ^ 2 / (2 * ρ ^ 2) =
      -(x ^ 2 / (2 * (σ ^ 2 + ρ ^ 2))) +
        m ^ 2 / (2 * σ ^ 2) +
        -(x - ((σ ^ 2 + ρ ^ 2) / σ ^ 2) * m) ^ 2 /
          (2 * (ρ ^ 2 * (σ ^ 2 + ρ ^ 2) / σ ^ 2)) := by
    field_simp [hσ.ne', hρ.ne', hv.ne']
    ring
  have hneg : -x ^ 2 / (2 * (σ ^ 2 + ρ ^ 2)) = -(x ^ 2 / (2 * (σ ^ 2 + ρ ^ 2))) := by ring
  rw [hpref, hneg, hexp_eq, Real.exp_add, Real.exp_add]
  ring

/-- Product form of `densityRatio` across coordinates. -/
lemma densityRatio_eq_prod {d : ℕ} {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (μ x : Fin d → ℝ) :
    densityRatio σ ρ μ x =
      ∏ i : Fin d,
        (Real.sqrt (1 + snrRatio σ ρ) * Real.exp ((μ i) ^ 2 / (2 * σ ^ 2)) *
          Real.exp (-(x i - ((σ ^ 2 + ρ ^ 2) / σ ^ 2) * μ i) ^ 2 /
            (2 * (ρ ^ 2 * (σ ^ 2 + ρ ^ 2) / σ ^ 2)))) := by
  have h1 : 0 < 1 + snrRatio σ ρ := by linarith [snrRatio_pos hσ hρ]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, ← Real.exp_sum]
  unfold densityRatio densityPeak normSq modeCenter
  have hpow : Real.sqrt (1 + snrRatio σ ρ) ^ d = (1 + snrRatio σ ρ) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1.le]
    ring_nf
  have hsum1 : ∑ i : Fin d, (μ i) ^ 2 / (2 * σ ^ 2) = (∑ i : Fin d, (μ i) ^ 2) / (2 * σ ^ 2) :=
    (Finset.sum_div _ _ _).symm
  have hsum2 : ∑ i : Fin d, -(x i - ((σ ^ 2 + ρ ^ 2) / σ ^ 2) * μ i) ^ 2 /
        (2 * (ρ ^ 2 * (σ ^ 2 + ρ ^ 2) / σ ^ 2)) =
      -(∑ i : Fin d, (x i - ((σ ^ 2 + ρ ^ 2) / σ ^ 2) * μ i) ^ 2) /
        (2 * (ρ ^ 2 * (σ ^ 2 + ρ ^ 2) / σ ^ 2)) := by
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  simp only [Pi.sub_apply]
  rw [hpow, hsum1, hsum2, mul_assoc]

/-- Exact Radon–Nikodym identity `Q_μ = P.withDensity (ENNReal.ofReal ∘ r_μ)`. -/
theorem targetMeasure_eq_withDensity_proposalMeasure (d : ℕ) {σ ρ : ℝ}
    (hσ : 0 < σ) (hρ : 0 < ρ) (μ : Fin d → ℝ) :
    targetMeasure d μ ρ =
      (proposalMeasure d σ ρ).withDensity (fun x => ENNReal.ofReal (densityRatio σ ρ μ x)) := by
  rw [targetMeasure_eq_pi]
  refine Measure.pi_eq (μ := fun i : Fin d => gaussianReal (μ i) (targetVar ρ)) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  let g : Fin d → ℝ → ℝ := fun i t =>
    Real.sqrt (1 + snrRatio σ ρ) * Real.exp ((μ i) ^ 2 / (2 * σ ^ 2)) *
      Real.exp (-(t - ((σ ^ 2 + ρ ^ 2) / σ ^ 2) * μ i) ^ 2 /
        (2 * (ρ ^ 2 * (σ ^ 2 + ρ ^ 2) / σ ^ 2)))
  have hg_pos : ∀ i t, 0 ≤ g i t := fun i t => by
    dsimp only [g]; positivity
  have hfactor : ∀ i : Fin d,
      gaussianReal (μ i) (targetVar ρ) =
        (gaussianReal 0 (proposalVar σ ρ)).withDensity (fun t => ENNReal.ofReal (g i t)) := by
    intro i
    rw [gaussianReal_of_var_ne_zero _ (targetVar_ne_zero hρ),
      gaussianReal_of_var_ne_zero _ (proposalVar_ne_zero hσ hρ),
      ← withDensity_mul volume (measurable_gaussianPDF _ _)
        ((by dsimp only [g]; fun_prop : Measurable (g i)).ennreal_ofReal)]
    congr 1; ext t
    simp only [gaussianPDF, Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← gaussianPDFReal_ratio_1d hσ hρ]
  have hint1d : ∀ i : Fin d,
      IntegrableOn (g i) (s i) (gaussianReal 0 (proposalVar σ ρ)) := by
    intro i
    have hfin : (∫⁻ t in s i, ENNReal.ofReal (g i t)
        ∂(gaussianReal 0 (proposalVar σ ρ))) < ∞ := by
      rw [← withDensity_apply _ (hs i), ← hfactor i]
      exact measure_lt_top _ _
    refine ⟨(by dsimp only [g]; fun_prop : Measurable (g i)).aestronglyMeasurable, ?_⟩
    have hnn : ∀ t, ‖g i t‖ₑ = ENNReal.ofReal (g i t) := fun t =>
      Real.enorm_eq_ofReal (hg_pos i t)
    simpa [HasFiniteIntegral, hnn] using hfin
  have h1d : ∀ i : Fin d,
      gaussianReal (μ i) (targetVar ρ) (s i) =
        ENNReal.ofReal (∫ t in s i, g i t ∂(gaussianReal 0 (proposalVar σ ρ))) := by
    intro i
    rw [hfactor i, withDensity_apply _ (hs i),
      ← ofReal_integral_eq_lintegral_ofReal (hint1d i) (ae_of_all _ fun t => hg_pos i t)]
  have hprod_eq : ∀ x : Fin d → ℝ,
      (Set.univ.pi s).indicator (fun y => densityRatio σ ρ μ y) x =
        ∏ i : Fin d, (s i).indicator (g i) (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, densityRatio_eq_prod hσ hρ]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      rcases hx with ⟨i, hi⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (g i))
  have hL : ∫⁻ x in Set.univ.pi s, ENNReal.ofReal (densityRatio σ ρ μ x) ∂(proposalMeasure d σ ρ) =
      ENNReal.ofReal (∫ x in Set.univ.pi s, densityRatio σ ρ μ x ∂(proposalMeasure d σ ρ)) := by
    have hint_prod : Integrable (fun x : Fin d → ℝ => ∏ i : Fin d, (s i).indicator (g i) (x i))
        (proposalMeasure d σ ρ) := by
      rw [proposalMeasure_eq_pi]
      refine Integrable.fintype_prod_dep fun i => ?_
      rw [integrable_indicator_iff (hs i)]
      exact hint1d i
    have hint : IntegrableOn (densityRatio σ ρ μ) (Set.univ.pi s) (proposalMeasure d σ ρ) := by
      rw [← integrable_indicator_iff (MeasurableSet.univ_pi hs)]
      exact hint_prod.congr (ae_of_all _ fun x => (hprod_eq x).symm)
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x => (densityRatio_pos hσ hρ μ x).le)]
  rw [hL, ← integral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hprod_eq]
  rw [proposalMeasure_eq_pi, MeasureTheory.integral_fintype_prod_eq_prod]
  have hnn_int : ∀ i : Fin d, 0 ≤ ∫ t, (s i).indicator (g i) t
      ∂(gaussianReal 0 (proposalVar σ ρ)) := fun i =>
    integral_nonneg fun t => Set.indicator_nonneg (fun _ _ => hg_pos i t) t
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hnn_int i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator (hs i), h1d i]

lemma targetMeasure_apply_eq_lintegral (d : ℕ) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    targetMeasure d μ ρ A =
      ∫⁻ x in A, ENNReal.ofReal (densityRatio σ ρ μ x) ∂(proposalMeasure d σ ρ) := by
  rw [targetMeasure_eq_withDensity_proposalMeasure d hσ hρ μ, withDensity_apply _ hA]

/-! ### Closed-Form KL Divergence and Mutual Information -/

lemma integral_sq_sub_gaussianReal (m c : ℝ) (v : ℝ≥0) :
    ∫ x, (x - c) ^ 2 ∂(gaussianReal m v) = (v : ℝ) + (m - c) ^ 2 := by
  have hm2 : MemLp id 2 (gaussianReal m v) := memLp_id_gaussianReal 2
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal m v) := hm2.integrable_sq
  have hid : Integrable (fun x : ℝ => x) (gaussianReal m v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hvar : ∫ x, (x - m) ^ 2 ∂(gaussianReal m v) = (v : ℝ) := by
    have h := variance_fun_id_gaussianReal (μ := m) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
    exact h
  have hexp : (fun x : ℝ => (x - c) ^ 2) =
      fun x => (x - m) ^ 2 + 2 * (m - c) * (x - m) + (m - c) ^ 2 := by
    ext x; ring
  rw [hexp]
  have h1 : Integrable (fun x : ℝ => (x - m) ^ 2) (gaussianReal m v) := by
    have : (fun x : ℝ => (x - m) ^ 2) = fun x => x ^ 2 + ((-2 * m) * x + m ^ 2) := by
      ext x; ring
    rw [this]
    exact hsq.add ((hid.const_mul _).add (integrable_const _))
  have h2 : Integrable (fun x : ℝ => 2 * (m - c) * (x - m)) (gaussianReal m v) :=
    (hid.sub (integrable_const m)).const_mul _
  have h12 : Integrable (fun x : ℝ => (x - m) ^ 2 + 2 * (m - c) * (x - m)) (gaussianReal m v) :=
    h1.add h2
  rw [integral_add h12 (integrable_const _), integral_add h1 h2, hvar,
    integral_const_mul, integral_sub hid (integrable_const m), integral_id_gaussianReal,
    integral_const, probReal_univ, one_smul, sub_self, mul_zero, add_zero, integral_const,
    probReal_univ, one_smul]

lemma integral_coord_sq_sub_targetMeasure (d : ℕ) (μ : Fin d → ℝ) (ρ : ℝ) (i : Fin d) (c : ℝ) :
    ∫ x, (x i - c) ^ 2 ∂(targetMeasure d μ ρ) = ρ ^ 2 + (μ i - c) ^ 2 := by
  have hmp : MeasurePreserving (fun x : Fin d → ℝ => x i) (targetMeasure d μ ρ)
      (gaussianReal (μ i) (targetVar ρ)) := by
    rw [targetMeasure_eq_pi]
    exact measurePreserving_eval _ i
  have h : ∫ x, (x i - c) ^ 2 ∂(targetMeasure d μ ρ) =
      ∫ t, (t - c) ^ 2 ∂(gaussianReal (μ i) (targetVar ρ)) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
  rw [h, integral_sq_sub_gaussianReal]
  rfl

lemma integrable_coord_sq_sub_targetMeasure (d : ℕ) (μ : Fin d → ℝ) (ρ : ℝ) (i : Fin d) (c : ℝ) :
    Integrable (fun x : Fin d → ℝ => (x i - c) ^ 2) (targetMeasure d μ ρ) := by
  have hmp : MeasurePreserving (fun x : Fin d → ℝ => x i) (targetMeasure d μ ρ)
      (gaussianReal (μ i) (targetVar ρ)) := by
    rw [targetMeasure_eq_pi]
    exact measurePreserving_eval _ i
  have hsub : Integrable (fun t : ℝ => (t - c) ^ 2) (gaussianReal (μ i) (targetVar ρ)) := by
    have hsq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal (μ i) (targetVar ρ)) :=
      (memLp_id_gaussianReal (μ := μ i) (v := targetVar ρ) 2).integrable_sq
    have hid : Integrable (fun t : ℝ => t) (gaussianReal (μ i) (targetVar ρ)) :=
      (memLp_id_gaussianReal (μ := μ i) (v := targetVar ρ) 1).integrable le_rfl
    have : (fun t : ℝ => (t - c) ^ 2) = fun t => t ^ 2 + ((-2 * c) * t + c ^ 2) := by
      ext t; ring
    rw [this]
    exact hsq.add ((hid.const_mul _).add (integrable_const _))
  exact hmp.integrable_comp_of_integrable hsub

lemma integrable_log_densityRatio (d : ℕ) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (μ : Fin d → ℝ) :
    Integrable (fun x => Real.log (densityRatio σ ρ μ x)) (targetMeasure d μ ρ) := by
  have hlog : ∀ x : Fin d → ℝ,
      Real.log (densityRatio σ ρ μ x) =
        Real.log (densityPeak d σ ρ μ) -
          (∑ i : Fin d, (x i - modeCenter σ ρ μ i) ^ 2) /
            (2 * (ρ ^ 2 * (σ ^ 2 + ρ ^ 2) / σ ^ 2)) := by
    intro x
    unfold densityRatio normSq
    rw [Real.log_mul (densityPeak_pos d hσ hρ μ).ne' (Real.exp_pos _).ne', Real.log_exp]
    simp only [Pi.sub_apply]
    ring
  simp_rw [hlog]
  refine (integrable_const _).sub ?_
  refine (integrable_finsetSum Finset.univ fun i _ =>
    integrable_coord_sq_sub_targetMeasure d μ ρ i (modeCenter σ ρ μ i)).div_const _

/-- Closed-form Gaussian KL divergence formula. -/
theorem klGauss_eq (d : ℕ) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (μ : Fin d → ℝ) :
    klGauss d σ ρ μ =
      ((d : ℝ) / 2) * (Real.log (1 + snrRatio σ ρ) - snrRatio σ ρ / (1 + snrRatio σ ρ)) +
        normSq μ / (2 * (σ ^ 2 + ρ ^ 2)) := by
  unfold klGauss
  have hlog : ∀ x : Fin d → ℝ,
      Real.log (densityRatio σ ρ μ x) =
        Real.log (densityPeak d σ ρ μ) -
          (∑ i : Fin d, (x i - modeCenter σ ρ μ i) ^ 2) /
            (2 * (ρ ^ 2 * (σ ^ 2 + ρ ^ 2) / σ ^ 2)) := by
    intro x
    unfold densityRatio normSq
    rw [Real.log_mul (densityPeak_pos d hσ hρ μ).ne' (Real.exp_pos _).ne', Real.log_exp]
    simp only [Pi.sub_apply]
    ring
  simp_rw [hlog]
  have hint_sum : Integrable (fun x : Fin d → ℝ => ∑ i : Fin d, (x i - modeCenter σ ρ μ i) ^ 2)
      (targetMeasure d μ ρ) :=
    integrable_finsetSum Finset.univ fun i _ =>
      integrable_coord_sq_sub_targetMeasure d μ ρ i (modeCenter σ ρ μ i)
  rw [integral_sub (integrable_const _) (hint_sum.div_const _), integral_const, probReal_univ,
    one_smul, integral_div, integral_finsetSum _ fun i _ =>
      integrable_coord_sq_sub_targetMeasure d μ ρ i (modeCenter σ ρ μ i)]
  simp_rw [integral_coord_sq_sub_targetMeasure]
  have hpeak : Real.log (densityPeak d σ ρ μ) =
      ((d : ℝ) / 2) * Real.log (1 + snrRatio σ ρ) + normSq μ / (2 * σ ^ 2) := by
    unfold densityPeak
    have h1 : 0 < 1 + snrRatio σ ρ := by linarith [snrRatio_pos hσ hρ]
    rw [Real.log_mul (Real.rpow_pos_of_pos h1 _).ne' (Real.exp_pos _).ne',
      Real.log_rpow h1, Real.log_exp]
  have hdiff : ∀ i : Fin d, (μ i - modeCenter σ ρ μ i) ^ 2 = (ρ ^ 2 / σ ^ 2) ^ 2 * (μ i) ^ 2 := by
    intro i; unfold modeCenter; field_simp [hσ.ne']; ring
  simp_rw [hdiff]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  change Real.log (densityPeak d σ ρ μ) -
      ((d : ℝ) * ρ ^ 2 + (ρ ^ 2 / σ ^ 2) ^ 2 * normSq μ) /
        (2 * (ρ ^ 2 * (σ ^ 2 + ρ ^ 2) / σ ^ 2)) = _
  rw [hpeak]
  have hv : 0 < σ ^ 2 + ρ ^ 2 := by positivity
  unfold snrRatio
  field_simp [hσ.ne', hρ.ne', hv.ne']
  ring

lemma klGauss_eq_mutualInfo_add (d : ℕ) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (μ : Fin d → ℝ) :
    klGauss d σ ρ μ =
      mutualInfo d σ ρ + (normSq μ - (d : ℝ) * σ ^ 2) / (2 * (σ ^ 2 + ρ ^ 2)) := by
  rw [klGauss_eq d hσ hρ μ]
  unfold mutualInfo snrRatio
  have hv : 0 < σ ^ 2 + ρ ^ 2 := by positivity
  field_simp [hρ.ne', hv.ne']
  ring

lemma klGauss_pos {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (μ : Fin d → ℝ) :
    0 < klGauss d σ ρ μ := by
  rw [klGauss_eq d hσ hρ μ]
  have hlam : 0 < snrRatio σ ρ := snrRatio_pos hσ hρ
  have hlog_gt : snrRatio σ ρ / (1 + snrRatio σ ρ) < Real.log (1 + snrRatio σ ρ) := by
    have hu : (1 + snrRatio σ ρ)⁻¹ ≠ 1 := by
      intro h
      have h1 : 1 + snrRatio σ ρ = 1 := inv_eq_one.mp h
      linarith
    have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + snrRatio σ ρ)) hu
    rw [Real.log_inv] at hlt
    have heq : 1 - (1 + snrRatio σ ρ)⁻¹ = snrRatio σ ρ / (1 + snrRatio σ ρ) := by
      field_simp [(by linarith : 0 < 1 + snrRatio σ ρ).ne']
      ring
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have h1 : 0 < ((d : ℝ) / 2) * (Real.log (1 + snrRatio σ ρ) - snrRatio σ ρ / (1 + snrRatio σ ρ)) :=
    mul_pos hd_pos (sub_pos.mpr hlog_gt)
  have h2 : 0 ≤ normSq μ / (2 * (σ ^ 2 + ρ ^ 2)) := div_nonneg (normSq_nonneg μ) (by positivity)
  linarith

lemma klGauss_ge_zero_mean (d : ℕ) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (μ : Fin d → ℝ) :
    klGauss d σ ρ 0 ≤ klGauss d σ ρ μ := by
  rw [klGauss_eq d hσ hρ 0, klGauss_eq d hσ hρ μ, normSq_zero, zero_div, add_zero]
  have h2 : 0 ≤ normSq μ / (2 * (σ ^ 2 + ρ ^ 2)) := div_nonneg (normSq_nonneg μ) (by positivity)
  linarith

lemma priorMeasure_eq_targetMeasure (d : ℕ) (σ : ℝ) :
    priorMeasure d σ = targetMeasure d 0 σ := by
  rw [priorMeasure_eq_pi, targetMeasure_eq_pi]
  rfl

lemma integral_normSq_priorMeasure (d : ℕ) (σ : ℝ) :
    ∫ μ, normSq μ ∂(priorMeasure d σ) = (d : ℝ) * σ ^ 2 := by
  rw [priorMeasure_eq_targetMeasure]
  unfold normSq
  have hint : ∀ i : Fin d, Integrable (fun μ : Fin d → ℝ => (μ i) ^ 2) (targetMeasure d 0 σ) := fun i => by
    simpa [sub_zero] using integrable_coord_sq_sub_targetMeasure d 0 σ i 0
  rw [integral_finsetSum _ fun i _ => hint i]
  have hcoord : ∀ i : Fin d, ∫ μ : Fin d → ℝ, (μ i) ^ 2 ∂(targetMeasure d 0 σ) = σ ^ 2 := fun i => by
    simpa [sub_zero] using integral_coord_sq_sub_targetMeasure d 0 σ i 0
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma integrable_normSq_priorMeasure (d : ℕ) (σ : ℝ) :
    Integrable (fun μ : Fin d → ℝ => normSq μ) (priorMeasure d σ) := by
  rw [priorMeasure_eq_targetMeasure]
  unfold normSq
  exact integrable_finsetSum _ fun i _ => by
    simpa [sub_zero] using integrable_coord_sq_sub_targetMeasure d 0 σ i 0

lemma integrable_klGauss_priorMeasure (d : ℕ) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    Integrable (fun μ : Fin d → ℝ => klGauss d σ ρ μ) (priorMeasure d σ) := by
  simp_rw [klGauss_eq_mutualInfo_add d hσ hρ]
  exact (integrable_const _).add
    (((integrable_normSq_priorMeasure d σ).sub (integrable_const _)).div_const _)

/-- Gaussian-prior expectation of KL divergence equals mutual information `I_d`. -/
theorem integral_klGauss_eq_mutualInfo (d : ℕ) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    ∫ μ, klGauss d σ ρ μ ∂(priorMeasure d σ) = mutualInfo d σ ρ := by
  simp_rw [klGauss_eq_mutualInfo_add d hσ hρ]
  have hint : Integrable (fun μ : Fin d → ℝ => (normSq μ - (d : ℝ) * σ ^ 2) / (2 * (σ ^ 2 + ρ ^ 2)))
      (priorMeasure d σ) :=
    ((integrable_normSq_priorMeasure d σ).sub (integrable_const _)).div_const _
  rw [integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    integral_div, integral_sub (integrable_normSq_priorMeasure d σ) (integrable_const _),
    integral_normSq_priorMeasure, integral_const, probReal_univ, one_smul, sub_self, zero_div,
    add_zero]

/-! ### Scale and Orthogonal Invariance of Ball Masses -/

/-- Rescaling `proposalMeasure d σ ρ` by `1 / s_P` yields `stdGauss d`. -/
lemma proposalMeasure_map_div_std (d : ℕ) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    (proposalMeasure d σ ρ).map (fun x i => x i / proposalStd σ ρ) = stdGauss d := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : Fin d → ℝ => fun i => x i / proposalStd σ ρ) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => (· / proposalStd σ ρ) ⁻¹' s i := by
    ext x; simp
  rw [hpre, proposalMeasure_eq_pi, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : (gaussianReal 0 (proposalVar σ ρ)).map (· / proposalStd σ ρ) = gaussianReal 0 1 := by
    rw [gaussianReal_map_div_const, zero_div]
    congr 1
    ext
    change (σ ^ 2 + ρ ^ 2) / (proposalStd σ ρ) ^ 2 = 1
    rw [proposalStd_sq hσ hρ]
    exact div_self (by positivity)
  rw [← h1, Measure.map_apply (by fun_prop) (hs i)]

/-- Householder orthogonal reflection sending any vector `v : EuclideanSpace ℝ (Fin d)`
to `‖v‖ • e₁` when `1 ≤ d`. -/
noncomputable def householderToE1 {d : ℕ} (hd : 1 ≤ d)
    (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  let e1 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let target : EuclideanSpace ℝ (Fin d) := ‖v‖ • e1
  let w : EuclideanSpace ℝ (Fin d) := v - target
  if hw : w = 0 then
    LinearIsometryEquiv.refl ℝ _
  else
    let c : ℝ := 2 / ‖w‖ ^ 2
    let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearMap.id - c • ((innerSL ℝ w).toLinearMap.smulRight w)
    have hnorm : ∀ x, ‖f x‖ = ‖x‖ := by
      intro x
      have hwpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        simp only [f, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
          LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
          norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
          real_inner_comm w x]
        have hc : c * ‖w‖ ^ 2 = 2 := div_mul_cancel₀ 2 hwpos.ne'
        have hc2 : (|c| * (|@inner ℝ _ _ w x| * ‖w‖)) ^ 2 =
            c ^ 2 * (@inner ℝ _ _ w x) ^ 2 * ‖w‖ ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
        rw [hc2]
        nlinarith [hc]
      nlinarith [norm_nonneg (f x), norm_nonneg x]
    have hinv : ∀ x, f (f x) = x := by
      intro x
      have hwpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
      have hc : c * ‖w‖ ^ 2 = 2 := div_mul_cancel₀ 2 hwpos.ne'
      simp only [f, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
        LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      rw [sub_sub, smul_smul, smul_smul, ← add_smul]
      have hcoef : c * @inner ℝ _ _ w x +
          c * (@inner ℝ _ _ w x - c * (@inner ℝ _ _ w x * ‖w‖ ^ 2)) = 0 := by
        calc c * @inner ℝ _ _ w x +
              c * (@inner ℝ _ _ w x - c * (@inner ℝ _ _ w x * ‖w‖ ^ 2))
            = c * @inner ℝ _ _ w x * (2 - c * ‖w‖ ^ 2) := by ring
          _ = 0 := by rw [hc]; ring
      rw [hcoef, zero_smul, sub_zero]
    { toLinearEquiv := LinearEquiv.ofInvolutive f hinv
      norm_map' := hnorm }

lemma householderToE1_apply {d : ℕ} (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin d)) :
    householderToE1 hd v v = ‖v‖ • EuclideanSpace.single ⟨0, hd⟩ 1 := by
  set e1 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  set target : EuclideanSpace ℝ (Fin d) := ‖v‖ • e1
  set w : EuclideanSpace ℝ (Fin d) := v - target
  by_cases hw : w = 0
  · have hw' : v - ‖v‖ • EuclideanSpace.single ⟨0, hd⟩ 1 = 0 := hw
    have hEq : householderToE1 hd v = LinearIsometryEquiv.refl ℝ _ := by
      unfold householderToE1
      simp only [hw', ↓reduceDIte]
    rw [hEq]
    exact sub_eq_zero.mp hw
  · have hw' : ¬(v - ‖v‖ • EuclideanSpace.single ⟨0, hd⟩ 1 = 0) := hw
    have hwpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    have ht_norm : ‖target‖ = ‖v‖ := by
      simp [target, e1, norm_smul]
    have hinner : 2 * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w v = ‖w‖ ^ 2 := by
      have h : ‖w‖ ^ 2 = ‖v‖ ^ 2 - 2 * @inner ℝ _ _ v target + ‖target‖ ^ 2 :=
        norm_sub_sq_real v target
      have h1 : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w v =
          ‖v‖ ^ 2 - @inner ℝ (EuclideanSpace ℝ (Fin d)) _ target v := by
        simp [w, inner_sub_left]
      have h2 : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ v target =
          @inner ℝ (EuclideanSpace ℝ (Fin d)) _ target v := real_inner_comm _ _
      rw [ht_norm, h2] at h
      linarith
    have hval : householderToE1 hd v v =
        v - (2 / ‖w‖ ^ 2) • (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ w v • w) := by
      unfold householderToE1
      simp only [hw', ↓reduceDIte]
      rfl
    rw [hval, smul_smul]
    have hcoef : 2 / ‖w‖ ^ 2 * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w v = 1 := by
      rw [div_mul_eq_mul_div, hinner, div_self hwpos.ne']
    rw [hcoef, one_smul]
    simp [w]

/-- Orthogonal invariance of `stdGauss d` on balls: `stdGauss d (B(v, R))` depends only on `‖v‖`. -/
lemma stdGauss_closedBallE_eq_stdBallMass {d : ℕ} (hd : 1 ≤ d) (v : Fin d → ℝ) (R : ℝ) :
    (stdGauss d (closedBallE v R)).toReal = stdBallMass d (Real.sqrt (normSq v)) R := by
  let fromE : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  let toE : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := fromE.symm
  have hpi : (stdGauss d).map toE = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    unfold stdGauss
    exact map_pi_eq_stdGaussian
  let U := householderToE1 hd (toE v)
  have hU : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map U =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    stdGaussian_map U
  let v0 : Fin d → ℝ := fun i => if i.1 = 0 then Real.sqrt (normSq v) else 0
  have hnorm_v : ‖toE v‖ = Real.sqrt (normSq v) := by
    rw [EuclideanSpace.norm_eq]
    unfold normSq
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [toE, fromE]
  have hUv : U (toE v) = toE v0 := by
    rw [householderToE1_apply, hnorm_v]
    ext i
    change Real.sqrt (normSq v) * (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i = v0 i
    simp only [v0, EuclideanSpace.single, PiLp.ofLp_single]
    by_cases hi : i.1 = 0
    · have hfin : i = ⟨0, hd⟩ := Fin.ext hi
      subst hfin
      simp
    · have hfin : i ≠ ⟨0, hd⟩ := fun h => hi (congrArg Fin.val h)
      simp [hi, hfin]
  have hmeas_toE : Measurable (toE : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    toE.continuous.measurable
  have hmeas_fromE : Measurable (fromE : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) :=
    fromE.continuous.measurable
  have hmeas_U : Measurable (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    U.continuous.measurable
  let S0 : Set (EuclideanSpace ℝ (Fin d)) := fromE ⁻¹' closedBallE v0 R
  have hS0 : MeasurableSet S0 := (closedBallE_measurableSet v0 R).preimage hmeas_fromE
  have hset : toE ⁻¹' (U ⁻¹' S0) = closedBallE v R := by
    ext x
    simp only [S0, Set.mem_preimage, closedBallE, Set.mem_ofPred_eq]
    have hnorm_eq : ∀ y z : Fin d → ℝ, normSq (y - z) = ‖toE y - toE z‖ ^ 2 := by
      intro y z
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      unfold normSq
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [toE, fromE]
    have hlhs : normSq (fromE (U (toE x)) - v0) = ‖U (toE x) - U (toE v)‖ ^ 2 := by
      rw [hnorm_eq, show toE (fromE (U (toE x))) = U (toE x) from fromE.symm_apply_apply _, hUv]
    rw [hlhs, ← map_sub, U.norm_map, ← hnorm_eq]
  have hset2 : toE ⁻¹' S0 = closedBallE v0 R := by
    ext x
    simp [S0, toE, fromE]
  have hm : stdGauss d (closedBallE v R) = stdGauss d (closedBallE v0 R) := by
    calc stdGauss d (closedBallE v R)
        = stdGauss d (toE ⁻¹' (U ⁻¹' S0)) := by rw [hset]
      _ = ((stdGauss d).map toE) (U ⁻¹' S0) := (Measure.map_apply hmeas_toE (hS0.preimage hmeas_U)).symm
      _ = (((stdGauss d).map toE).map U) S0 := (Measure.map_apply hmeas_U hS0).symm
      _ = ((stdGauss d).map toE) S0 := by rw [hpi, hU]
      _ = stdGauss d (toE ⁻¹' S0) := Measure.map_apply hmeas_toE hS0
      _ = stdGauss d (closedBallE v0 R) := by rw [hset2]
  unfold stdBallMass
  rw [hm]

/-- Scale + orthogonal invariance: `ballMass d σ ρ μ R = stdBallMass d a R` with
`a = ‖μ‖ s_P / σ²`. -/
theorem ballMass_eq_stdBallMass {d : ℕ} (hd : 1 ≤ d) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (μ : Fin d → ℝ) (R : ℝ) :
    ballMass d σ ρ μ R =
      stdBallMass d (Real.sqrt (normSq μ) * proposalStd σ ρ / σ ^ 2) R := by
  unfold ballMass
  let sP := proposalStd σ ρ
  have hsP : 0 < sP := proposalStd_pos hσ hρ
  let v : Fin d → ℝ := fun i => modeCenter σ ρ μ i / sP
  have hpre : (fun x : Fin d → ℝ => fun i => x i / sP) ⁻¹' closedBallE v R =
      closedBallE (modeCenter σ ρ μ) (sP * R) := by
    ext x
    simp only [Set.mem_preimage, closedBallE, Set.mem_ofPred_eq, normSq, Pi.sub_apply, v]
    have hsum : ∑ i : Fin d, (x i / sP - modeCenter σ ρ μ i / sP) ^ 2 =
        (∑ i : Fin d, (x i - modeCenter σ ρ μ i) ^ 2) / sP ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_div, div_pow]
    rw [hsum, div_le_iff₀ (sq_pos_of_pos hsP), mul_pow, mul_comm (sP ^ 2)]
  have hm : proposalMeasure d σ ρ (closedBallE (modeCenter σ ρ μ) (sP * R)) =
      stdGauss d (closedBallE v R) := by
    rw [← proposalMeasure_map_div_std d hσ hρ,
      Measure.map_apply (by fun_prop) (closedBallE_measurableSet v R), hpre]
  rw [hm, stdGauss_closedBallE_eq_stdBallMass hd v R]
  congr 1
  have hnorm : Real.sqrt (normSq v) = Real.sqrt (normSq μ) * sP / σ ^ 2 := by
    have hcoeff : ∀ i : Fin d, v i = (sP / σ ^ 2) * μ i := by
      intro i
      dsimp only [v, modeCenter]
      have hsq : σ ^ 2 + ρ ^ 2 = sP ^ 2 := (proposalStd_sq hσ hρ).symm
      rw [hsq]
      field_simp [hsP.ne', hσ.ne']
    have hv_eq : normSq v = (sP / σ ^ 2) ^ 2 * normSq μ := by
      rw [show v = fun i => (sP / σ ^ 2) * μ i from funext hcoeff, normSq_smul]
    rw [hv_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  rw [hnorm]

lemma stdBallMass_neg {d : ℕ} (hd : 1 ≤ d) (a R : ℝ) :
    stdBallMass d (-a) R = stdBallMass d a R := by
  have h1 := stdGauss_closedBallE_eq_stdBallMass hd (fun i : Fin d => if i.1 = 0 then -a else 0) R
  have h2 := stdGauss_closedBallE_eq_stdBallMass hd (fun i : Fin d => if i.1 = 0 then a else 0) R
  unfold stdBallMass at h1 h2 ⊢
  rw [h1, h2, normSq_e1 hd (-a), normSq_e1 hd a, neg_sq]

end GaussianAGRS
