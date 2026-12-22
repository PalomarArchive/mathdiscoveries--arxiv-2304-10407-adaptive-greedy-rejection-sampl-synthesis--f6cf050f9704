/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GaussianAGRS.GaussianSetup
public import Mathlib.Probability.Distributions.Gamma

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chi-Squared Radial Law, Spherical MGF Series, and Exact Radial Ball Integral

Proves:
1. Real Beta integral identity and `gammaMeasure` convolution (`gammaMeasure_conv`).
2. Chi-squared distribution of `normSq Z` for `Z ~ stdGauss m` (`m ≥ 1`).
3. Unified entire spherical MGF power series `sphMGF d z` matching `cosh z` at `d = 1`
   and the Beta-tilted integral for `d ≥ 2`.
4. Equation (1.6) of `proof.md`:
   `stdBallMass d a R = (2 / (2^(d/2) Γ(d/2))) * ∫ r in 0..R, r^(d-1) e^{-(r^2+a^2)/2} sphMGF d (a*r)`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace GaussianAGRS

lemma sphCoeff_zero (d : ℕ) : sphCoeff d 0 = 1 := by
  simp [sphCoeff]

lemma sphCoeff_succ (d n : ℕ) :
    sphCoeff d (n + 1) = sphCoeff d n * ((2 * (n : ℝ) + 1) / ((d : ℝ) + 2 * (n : ℝ))) := by
  unfold sphCoeff
  rw [Finset.prod_range_succ]

lemma sphCoeff_pos {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : 0 < sphCoeff d n := by
  unfold sphCoeff
  exact Finset.prod_pos fun j _ => div_pos (by positivity) (by positivity)

lemma sphCoeff_le_one {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : sphCoeff d n ≤ 1 := by
  induction n with
  | zero => rw [sphCoeff_zero]
  | succ n ih =>
    rw [sphCoeff_succ]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hfac : (2 * (n : ℝ) + 1) / ((d : ℝ) + 2 * (n : ℝ)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    nlinarith [sphCoeff_pos hd n]

lemma sphCoeff_one (n : ℕ) : sphCoeff 1 n = 1 := by
  unfold sphCoeff
  refine Finset.prod_eq_one fun j _ => ?_
  have hden : (1 : ℝ) + 2 * (j : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_one]
  field_simp [hden]
  ring

lemma sphCoeff_eq_gamma_ratio {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    sphCoeff d n =
      (Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma (1 / 2)) /
        (Real.Gamma ((n : ℝ) + (d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) := by
  induction n with
  | zero =>
    rw [sphCoeff_zero, Nat.cast_zero, zero_add, zero_add,
      div_self (Real.Gamma_pos_of_pos (by positivity)).ne',
      div_self (Real.Gamma_pos_of_pos (by positivity)).ne', div_one]
  | succ n ih =>
    rw [sphCoeff_succ, ih]
    have hn1 : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
    have hnd : (n : ℝ) + (d : ℝ) / 2 ≠ 0 := by positivity
    have hG1 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hGd : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hGnd : Real.Gamma ((n : ℝ) + (d : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hstep1 : Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 / 2) =
        ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) := by
      have heq : (((n + 1 : ℕ) : ℝ) + 1 / 2) = ((n : ℝ) + 1 / 2) + 1 := by push_cast; ring
      rw [heq, Real.Gamma_add_one hn1]
    have hstep2 : Real.Gamma (((n + 1 : ℕ) : ℝ) + (d : ℝ) / 2) =
        ((n : ℝ) + (d : ℝ) / 2) * Real.Gamma ((n : ℝ) + (d : ℝ) / 2) := by
      have heq : (((n + 1 : ℕ) : ℝ) + (d : ℝ) / 2) = ((n : ℝ) + (d : ℝ) / 2) + 1 := by
        push_cast; ring
      rw [heq, Real.Gamma_add_one hnd]
    rw [hstep1, hstep2]
    have hden : (d : ℝ) + 2 * (n : ℝ) ≠ 0 := by positivity
    field_simp [hG1, hGd, hGnd, hnd, hden]
    ring

lemma summable_sphMGF_term {d : ℕ} (hd : 1 ≤ d) (z : ℝ) :
    Summable fun n : ℕ => sphCoeff d n / (Nat.factorial (2 * n) : ℝ) * z ^ (2 * n) := by
  have hexp : Summable fun m : ℕ => |z| ^ m / (Nat.factorial m : ℝ) := by
    simpa [div_eq_mul_inv, mul_comm] using Real.summable_pow_div_factorial |z|
  have heven : Summable fun n : ℕ => |z| ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) :=
    hexp.comp_injective (fun _ _ h => by omega)
  refine Summable.of_norm_bounded heven fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_pos (sphCoeff_pos hd n), abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  have hc : sphCoeff d n ≤ 1 := sphCoeff_le_one hd n
  have hfac : (0 : ℝ) < (Nat.factorial (2 * n) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow : 0 ≤ |z| ^ (2 * n) := pow_nonneg (abs_nonneg z) _
  calc sphCoeff d n / (Nat.factorial (2 * n) : ℝ) * |z| ^ (2 * n)
      ≤ 1 / (Nat.factorial (2 * n) : ℝ) * |z| ^ (2 * n) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hfac.le) hpow
    _ = |z| ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) := by ring

lemma sphMGF_ge_one {d : ℕ} (hd : 1 ≤ d) (z : ℝ) : 1 ≤ sphMGF d z := by
  unfold sphMGF
  have h0 : (1 : ℝ) = sphCoeff d 0 / (Nat.factorial (2 * 0) : ℝ) * z ^ (2 * 0) := by
    simp [sphCoeff_zero]
  rw [h0]
  exact (summable_sphMGF_term hd z).le_tsum 0 fun n _ =>
    mul_nonneg (div_nonneg (sphCoeff_pos hd n).le (Nat.cast_nonneg _)) (Even.pow_nonneg (even_two_mul n) z)

lemma sphMGF_pos {d : ℕ} (hd : 1 ≤ d) (z : ℝ) : 0 < sphMGF d z :=
  lt_of_lt_of_le zero_lt_one (sphMGF_ge_one hd z)

lemma sphMGF_neg (d : ℕ) (z : ℝ) : sphMGF d (-z) = sphMGF d z := by
  unfold sphMGF
  congr 1; ext n
  rw [Even.neg_pow (even_two_mul n)]

lemma sphMGF_one (z : ℝ) : sphMGF 1 z = Real.cosh z := by
  unfold sphMGF
  simp_rw [sphCoeff_one, one_div]
  rw [Real.cosh_eq]
  have h1 : HasSum (fun m : ℕ => z ^ m / (Nat.factorial m : ℝ)) (Real.exp z) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp z
  have h2 : HasSum (fun m : ℕ => (-z) ^ m / (Nat.factorial m : ℝ)) (Real.exp (-z)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-z)
  have hsum : HasSum (fun m : ℕ => (z ^ m + (-z) ^ m) / (2 * (Nat.factorial m : ℝ)))
      ((Real.exp z + Real.exp (-z)) / 2) := by
    have ha := (h1.add h2).div_const 2
    refine ha.congr_fun fun m => ?_
    ring
  have hpair : ∀ n : ℕ,
      (z ^ (2 * n) + (-z) ^ (2 * n)) / (2 * (Nat.factorial (2 * n) : ℝ)) +
        (z ^ (2 * n + 1) + (-z) ^ (2 * n + 1)) / (2 * (Nat.factorial (2 * n + 1) : ℝ)) =
      (Nat.factorial (2 * n) : ℝ)⁻¹ * z ^ (2 * n) := by
    intro n
    have hev : (-z) ^ (2 * n) = z ^ (2 * n) := Even.neg_pow (even_two_mul n) z
    have hodd : (-z) ^ (2 * n + 1) = -z ^ (2 * n + 1) := Odd.neg_pow ⟨n, rfl⟩ z
    rw [hev, hodd, add_neg_cancel, zero_div, add_zero]
    field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos (2 * n))).ne']
    ring
  have hblocks : HasSum
      (fun n : ℕ => (Nat.factorial (2 * n) : ℝ)⁻¹ * z ^ (2 * n))
      ((Real.exp z + Real.exp (-z)) / 2) := by
    refine (hasSum_iff_tendsto_nat_of_summable_norm ?_).mpr ?_
    · have := (summable_sphMGF_term (by omega : 1 ≤ 1) z).norm
      simpa [sphCoeff_one, one_div] using this
    · have ht := hsum.tendsto_sum_nat.comp
        (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩ :
          Filter.Tendsto (fun n : ℕ => 2 * n) Filter.atTop Filter.atTop)
      refine ht.congr fun N => ?_
      change ∑ m ∈ Finset.range (2 * N), _ = _
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          ← ih, add_assoc, hpair N]
  exact hblocks.tsum_eq

/-! ### Real Beta Integral and Gamma Measure Convolution -/

lemma realBetaIntegral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) (Ioo 0 1) ∧
    ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have hconv : IntervalIntegrable
      (fun t : ℝ => (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1))
      volume 0 1 := Complex.betaIntegral_convergent (by simpa using ha) (by simpa using hb)
  have heq_fn : ∀ t ∈ Ioo (0 : ℝ) 1,
      ((t ^ (a - 1) * (1 - t) ^ (b - 1) : ℝ) : ℂ) =
        (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1) := by
    intro t ht
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le, Complex.ofReal_cpow (sub_pos.mpr ht.2).le,
      Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one]
  have hint_c : IntegrableOn
      (fun t : ℝ => (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1)) (Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hconv).mono_set Ioo_subset_Ioc_self
  have hint_r : IntegrableOn (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) (Ioo 0 1) := by
    refine hint_c.re.congr_fun (fun t ht => ?_) measurableSet_Ioo
    dsimp only
    rw [← heq_fn t ht]
    rfl
  refine ⟨hint_r, ?_⟩
  have hval := Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ)
    (by simpa using ha) (by simpa using hb)
  unfold Complex.betaIntegral at hval
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hval
  have hcast : (∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1)) =
      ((∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) : ℝ) : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun t ht => (heq_fn t ht).symm]
    exact Complex.ofRealCLM.integral_comp_comm hint_r
  rw [hcast, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div] at hval
  exact Complex.ofReal_injective hval

private lemma measurable_gammaPDF_ennreal (a r : ℝ) : Measurable (gammaPDF a r) :=
  (measurable_gammaPDFReal a r).ennreal_ofReal

lemma lintegral_gammaPDF_Ioo_conv {a b r z : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hz : 0 < z) :
    ∫⁻ x in Ioo 0 z, gammaPDF a r x * gammaPDF b r (z - x) = gammaPDF (a + b) r z := by
  have hGa_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hGb_pos : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  have hconv_eq : ∀ x ∈ Ioo 0 z,
      gammaPDF a r x * gammaPDF b r (z - x) =
        ENNReal.ofReal (r ^ (a + b) / (Real.Gamma a * Real.Gamma b) * Real.exp (-r * z) *
          (x ^ (a - 1) * (z - x) ^ (b - 1))) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hzx : 0 < z - x := sub_pos.mpr hx.2
    rw [gammaPDF_of_nonneg hx0.le, gammaPDF_of_nonneg hzx.le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hexp : Real.exp (-(r * x)) * Real.exp (-(r * (z - x))) = Real.exp (-r * z) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Real.rpow_add hr]
    calc r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) *
          (r ^ b / Real.Gamma b * (z - x) ^ (b - 1) * Real.exp (-(r * (z - x))))
        = (r ^ a * r ^ b) / (Real.Gamma a * Real.Gamma b) *
          (Real.exp (-(r * x)) * Real.exp (-(r * (z - x)))) *
          (x ^ (a - 1) * (z - x) ^ (b - 1)) := by ring
      _ = _ := by rw [hexp]
  rw [setLIntegral_congr_fun measurableSet_Ioo hconv_eq]
  have hscale : (fun t : ℝ => z * t) '' Ioo 0 1 = Ioo 0 z := by
    ext y
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨mul_pos hz ht0, by nlinarith⟩
    · intro hy
      exact ⟨y / z, ⟨div_pos hy.1 hz, (div_lt_one hz).mpr hy.2⟩, mul_div_cancel₀ y hz.ne'⟩
  rw [← hscale, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo
    (fun t _ => by simpa using ((hasDerivAt_id t).const_mul z).hasDerivWithinAt)
    (fun _ _ _ _ h => mul_le_mul_of_nonneg_left h hz.le)]
  have hbeta := realBetaIntegral ha hb
  have hterm : ∀ t ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal z *
        ENNReal.ofReal (r ^ (a + b) / (Real.Gamma a * Real.Gamma b) * Real.exp (-r * z) *
          ((z * t) ^ (a - 1) * (z - z * t) ^ (b - 1))) =
        ENNReal.ofReal (r ^ (a + b) / (Real.Gamma a * Real.Gamma b) * Real.exp (-r * z) *
          z ^ (a + b - 1)) * ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (b - 1)) := by
    intro t ht
    rw [← ENNReal.ofReal_mul hz.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow hz.le ht.1.le, show z - z * t = z * (1 - t) by ring,
      Real.mul_rpow hz.le (sub_pos.mpr ht.2).le]
    have hzpow : z * (z ^ (a - 1) * z ^ (b - 1)) = z ^ (a + b - 1) := by
      rw [← Real.rpow_add hz]
      nth_rw 1 [← Real.rpow_one z]
      rw [← Real.rpow_add hz]
      congr 1; ring
    have hpow2 : z * (r ^ (a + b) / (Real.Gamma a * Real.Gamma b) * Real.exp (-r * z) *
          (z ^ (a - 1) * t ^ (a - 1) * (z ^ (b - 1) * (1 - t) ^ (b - 1)))) =
        r ^ (a + b) / (Real.Gamma a * Real.Gamma b) * Real.exp (-r * z) *
          (z * (z ^ (a - 1) * z ^ (b - 1))) * (t ^ (a - 1) * (1 - t) ^ (b - 1)) := by ring
    rw [hpow2, hzpow]
  rw [setLIntegral_congr_fun measurableSet_Ioo hterm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hbeta.1
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
        mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)),
    hbeta.2, ← ENNReal.ofReal_mul (by positivity), gammaPDF_of_nonneg hz.le]
  congr 1
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hGab : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  field_simp [hGa, hGb, hGab]

/-- Sum of two independent Gamma random variables with the same rate `r` is Gamma. -/
theorem gammaMeasure_conv {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ((gammaMeasure a r).prod (gammaMeasure b r)).map (fun p : ℝ × ℝ => p.1 + p.2) =
      gammaMeasure (a + b) r := by
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have : IsProbabilityMeasure (gammaMeasure b r) := isProbabilityMeasure_gammaMeasure hb hr
  ext A hA
  rw [Measure.map_apply (by fun_prop) hA]
  conv_rhs => rw [gammaMeasure, withDensity_apply _ hA]
  have hprod : ((gammaMeasure a r).prod (gammaMeasure b r))
      ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' A) =
      ∫⁻ x, (∫⁻ y, A.indicator 1 (x + y) * gammaPDF b r y) * gammaPDF a r x := by
    have hm_ind : Measurable (fun z : ℝ × ℝ => ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' A).indicator (1 : (ℝ × ℝ) → ℝ≥0∞) z) :=
      Measurable.indicator measurable_const (hA.preimage (by fun_prop))
    rw [← lintegral_indicator_one (hA.preimage (by fun_prop)),
      lintegral_prod _ hm_ind.aemeasurable]
    have hm_inner : Measurable fun x : ℝ =>
        ∫⁻ y : ℝ, ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' A).indicator (1 : (ℝ × ℝ) → ℝ≥0∞) (x, y)
          ∂gammaMeasure b r := hm_ind.lintegral_prod_right'
    rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul volume (measurable_gammaPDF_ennreal a r) hm_inner]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]
    rw [mul_comm (gammaPDF a r x)]
    congr 1
    have hm_y : Measurable fun y : ℝ =>
        ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' A).indicator (1 : (ℝ × ℝ) → ℝ≥0∞) (x, y) :=
      hm_ind.comp (measurable_const.prodMk measurable_id)
    rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul volume (measurable_gammaPDF_ennreal b r) hm_y]
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]
    rw [mul_comm]
    rfl
  rw [hprod]
  have houter_ae : (fun x => (∫⁻ y, A.indicator 1 (x + y) * gammaPDF b r y) * gammaPDF a r x) =ᵐ[volume]
      fun x => ∫⁻ z, (if 0 < x ∧ x < z then A.indicator 1 z * (gammaPDF a r x * gammaPDF b r (z - x)) else 0) := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with x hx0
    by_cases hx : 0 < x
    · have hm_y : Measurable fun y : ℝ => A.indicator (1 : ℝ → ℝ≥0∞) (x + y) * gammaPDF b r y :=
        ((Measurable.indicator measurable_const hA).comp (measurable_const.add measurable_id)).mul
          (measurable_gammaPDF_ennreal b r)
      rw [← lintegral_mul_const _ hm_y]
      have htrans := lintegral_add_left_eq_self (μ := volume)
        (fun z => A.indicator 1 z * gammaPDF b r (z - x) * gammaPDF a r x) x
      simp only [add_sub_cancel_left] at htrans
      rw [htrans]
      refine lintegral_congr_ae ?_
      filter_upwards [volume.ae_ne x] with z hzx
      by_cases hxz : x < z
      · simp only [hx, hxz, and_self, ite_true]; ring
      · have hneg : z - x < 0 := sub_neg.mpr (lt_of_le_of_ne (not_lt.mp hxz) hzx)
        simp only [hx, hxz, and_false, ite_false, gammaPDF_of_neg hneg, mul_zero, zero_mul]
    · simp only [hx, false_and, ite_false, lintegral_zero,
        gammaPDF_of_neg (lt_of_le_of_ne (not_lt.mp hx) hx0), mul_zero]
  rw [lintegral_congr_ae houter_ae]
  have hmeas_2d : Measurable (fun p : ℝ × ℝ =>
      if 0 < p.1 ∧ p.1 < p.2 then A.indicator 1 p.2 * (gammaPDF a r p.1 * gammaPDF b r (p.2 - p.1)) else 0) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd)
    · exact ((Measurable.indicator measurable_const hA).comp measurable_snd).mul
        (((measurable_gammaPDF_ennreal a r).comp measurable_fst).mul
          ((measurable_gammaPDF_ennreal b r).comp (measurable_snd.sub measurable_fst)))
  rw [lintegral_lintegral_swap hmeas_2d.aemeasurable]
  have hz_ae : (fun z => ∫⁻ x, if 0 < x ∧ x < z then
        A.indicator 1 z * (gammaPDF a r x * gammaPDF b r (z - x)) else 0) =ᵐ[volume]
      fun z => A.indicator (gammaPDF (a + b) r) z := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with z hz0
    by_cases hz : 0 < z
    · have hind : (fun x => if 0 < x ∧ x < z then
            A.indicator 1 z * (gammaPDF a r x * gammaPDF b r (z - x)) else 0) =
          (Ioo 0 z).indicator (fun x => A.indicator 1 z * (gammaPDF a r x * gammaPDF b r (z - x))) := by
        ext x; simp [Set.indicator, mem_Ioo]
      have hne_top : A.indicator (1 : ℝ → ℝ≥0∞) z ≠ ∞ := by
        by_cases hAz : z ∈ A <;> simp [hAz]
      rw [hind, lintegral_indicator measurableSet_Ioo,
        lintegral_const_mul' _ _ hne_top,
        lintegral_gammaPDF_Ioo_conv ha hb hr hz]
      by_cases hAz : z ∈ A <;> simp [hAz]
    · have hneg : z < 0 := lt_of_le_of_ne (not_lt.mp hz) hz0
      have hnone : ∀ x : ℝ, ¬ (0 < x ∧ x < z) := fun x h => by linarith
      simp only [hnone, ite_false, lintegral_zero]
      by_cases hAz : z ∈ A <;> simp [hAz, gammaPDF_of_neg hneg]
  rw [lintegral_congr_ae hz_ae, lintegral_indicator hA]

/-- Square of a standard normal variable has law `Gamma(1/2, 1/2)` (`χ²₁`). -/
theorem gaussianReal_map_sq :
    (gaussianReal 0 1).map (fun x : ℝ => x ^ 2) = gammaMeasure (1 / 2) (1 / 2) := by
  ext A hA
  rw [Measure.map_apply (by fun_prop) hA,
    gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hA.preimage (by fun_prop)),
    gammaMeasure, withDensity_apply _ hA]
  rw [← lintegral_indicator (hA.preimage (by fun_prop)), ← lintegral_indicator hA]
  have hsplit : ∫⁻ x, ((fun y : ℝ => y ^ 2) ⁻¹' A).indicator (gaussianPDF 0 1) x =
      (∫⁻ x in Iio 0, ((fun y : ℝ => y ^ 2) ⁻¹' A).indicator (gaussianPDF 0 1) x) +
      (∫⁻ x in Ioi 0, ((fun y : ℝ => y ^ 2) ⁻¹' A).indicator (gaussianPDF 0 1) x) := by
    have hunion : Iio (0 : ℝ) ∪ Ioi 0 =ᵐ[volume] Set.univ := by
      have hcompl : Iio (0 : ℝ) ∪ Ioi 0 = ({0} : Set ℝ)ᶜ := by
        ext x
        simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
        exact (ne_iff_lt_or_gt (a := x) (b := 0)).symm
      rw [hcompl]
      exact ae_eq_univ.mpr (by simp)
    rw [← setLIntegral_univ, ← setLIntegral_congr hunion,
      lintegral_union (A := Iio (0 : ℝ)) (B := Ioi (0 : ℝ)) measurableSet_Ioi
        (Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm h1 h2)]
  have hsym : ∫⁻ x in Iio 0, ((fun y : ℝ => y ^ 2) ⁻¹' A).indicator (gaussianPDF 0 1) x =
      ∫⁻ x in Ioi 0, ((fun y : ℝ => y ^ 2) ⁻¹' A).indicator (gaussianPDF 0 1) x := by
    rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_neg_eq_self]
    refine lintegral_congr fun x => ?_
    have hmem : -x ∈ Iio (0 : ℝ) ↔ x ∈ Ioi 0 := by simp
    have hpdf : gaussianPDF 0 1 (-x) = gaussianPDF 0 1 x := by
      simp [gaussianPDF, gaussianPDFReal_def]
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · have hnx : -x ∈ Iio (0 : ℝ) := hmem.mpr hx
      rw [indicator_of_mem hnx, indicator_of_mem hx]
      by_cases hA2 : x ^ 2 ∈ A
      · simp [hA2, hpdf]
      · simp [hA2]
    · have hnx : -x ∉ Iio (0 : ℝ) := mt hmem.mp hx
      simp [hx, hnx]
  rw [hsplit, hsym, ← two_mul]
  have himg : (fun x : ℝ => x ^ 2) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext y
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact sq_pos_of_pos hx
    · intro hy; exact ⟨Real.sqrt y, Real.sqrt_pos.mpr hy, Real.sq_sqrt hy.le⟩
  have hrhs : ∫⁻ y, A.indicator (gammaPDF (1 / 2) (1 / 2)) y =
      ∫⁻ y in Ioi 0, A.indicator (gammaPDF (1 / 2) (1 / 2)) y := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr_ae ?_
    filter_upwards [volume.ae_ne (0 : ℝ)] with y hy0
    by_cases hy : 0 < y
    · simp [hy]
    · have hneg : y < 0 := lt_of_le_of_ne (not_lt.mp hy) hy0
      simp only [mem_Ioi, hy, not_false_eq_true, indicator_of_notMem]
      by_cases hAy : y ∈ A <;> simp [hAy, gammaPDF_of_neg hneg]
  rw [hrhs]
  conv_rhs => rw [← himg]
  rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
    (fun x _ => (hasDerivAt_pow 2 x).hasDerivWithinAt)
    (fun x hx y hy hxy => by nlinarith [mem_Ioi.mp hx, mem_Ioi.mp hy])]
  rw [← lintegral_const_mul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hxpos : 0 < x := hx
  by_cases hAx : x ^ 2 ∈ A
  · simp only [mem_preimage, hAx, indicator_of_mem, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [gammaPDF_of_nonneg (sq_nonneg x), gaussianPDF,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, Real.Gamma_one_half_eq]
    have hpow1 : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
    have hpow2 : (x ^ 2) ^ (1 / 2 - 1 : ℝ) = x⁻¹ := by
      have h : (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) := by norm_num
      rw [h, Real.rpow_neg (sq_nonneg x), ← Real.sqrt_eq_rpow, Real.sqrt_sq hxpos.le]
    rw [hpow1, hpow2, Real.sqrt_mul zero_le_two, mul_inv]
    field_simp [hxpos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne']
  · simp [hAx]

/-- For `m ≥ 1`, `normSq Z` under `Z ~ stdGauss m` has law `Gamma(m / 2, 1 / 2)` (`χ²_m`). -/
theorem stdGauss_map_normSq_eq_gammaMeasure :
    ∀ (m : ℕ), 1 ≤ m → (stdGauss m).map normSq = gammaMeasure ((m : ℝ) / 2) (1 / 2)
  | 0, hm => absurd hm (by omega)
  | 1, _ => by
    have hmp : MeasurePreserving (fun x : Fin 1 → ℝ => x 0) (stdGauss 1) (gaussianReal 0 1) := by
      unfold stdGauss; exact measurePreserving_eval _ 0
    have hsq : normSq = (fun t : ℝ => t ^ 2) ∘ (fun x : Fin 1 → ℝ => x 0) := by
      ext x; simp [normSq]
    have hmsq : Measurable (fun t : ℝ => t ^ 2) := by fun_prop
    rw [hsq, ← Measure.map_map hmsq (measurable_pi_apply 0), hmp.map_eq,
      gaussianReal_map_sq]
    norm_num
  | m + 2, _ => by
    have ih := stdGauss_map_normSq_eq_gammaMeasure (m + 1) (by omega)
    have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0)
        (stdGauss (m + 2)) ((gaussianReal 0 1).prod (stdGauss (m + 1))) := by
      unfold stdGauss
      exact measurePreserving_piFinSuccAbove _ 0
    have hdecomp : normSq (d := m + 2) =
        (fun p : ℝ × ℝ => p.1 + p.2) ∘
          (Prod.map (fun t : ℝ => t ^ 2) (normSq (d := m + 1))) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0) := by
      ext x
      simp only [Function.comp_apply, normSq]
      rw [Fin.sum_univ_succ]
      rfl
    have hm1 : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
    have hm2 : Measurable (Prod.map (fun t : ℝ => t ^ 2) (normSq (d := m + 1))) := by
      unfold normSq; fun_prop
    have hm3 : Measurable (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0) :=
      (MeasurableEquiv.piFinSuccAbove _ 0).measurable
    have hm_sq : Measurable (fun t : ℝ => t ^ 2) := by fun_prop
    have hm_nsq : Measurable (normSq (d := m + 1)) := by unfold normSq; fun_prop
    rw [hdecomp, ← Measure.map_map hm1 (hm2.comp hm3), ← Measure.map_map hm2 hm3, hmp.map_eq,
      ← Measure.map_prod_map _ _ hm_sq hm_nsq,
      gaussianReal_map_sq, ih,
      gammaMeasure_conv (by positivity) (by positivity) (by positivity)]
    congr 1
    push_cast
    ring

/-! ### Beta Integral Identity for `sphMGF` (`d ≥ 2`) and Equation (1.6) -/

lemma betaMoment_symm {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ∫ s in Ioo (-1 : ℝ) 1, (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * s ^ (2 * n) =
      Real.Gamma ((n : ℝ) + 1 / 2) * Real.Gamma (((d : ℝ) - 1) / 2) /
        Real.Gamma ((n : ℝ) + (d : ℝ) / 2) := by
  have hd1 : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hbeta := realBetaIntegral (a := (n : ℝ) + 1 / 2) (b := ((d : ℝ) - 1) / 2)
    (by positivity) hd1
  have hadd : ((n : ℝ) + 1 / 2) + ((d : ℝ) - 1) / 2 = (n : ℝ) + (d : ℝ) / 2 := by ring
  rw [← hadd, ← hbeta.2]
  have himg : (fun s : ℝ => s ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext y; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨s, ⟨h0, h1⟩, rfl⟩; exact ⟨sq_pos_of_pos h0, by nlinarith⟩
    · intro ⟨h0, h1⟩
      exact ⟨Real.sqrt y, ⟨Real.sqrt_pos.mpr h0, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using h1)⟩,
        Real.sq_sqrt h0.le⟩
  have hsplit : ∫ s in Ioo (-1 : ℝ) 1, (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * s ^ (2 * n) =
      (∫ s in Ioo (-1 : ℝ) 0, (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * s ^ (2 * n)) +
      (∫ s in Ioo (0 : ℝ) 1, (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * s ^ (2 * n)) := by
    have hunion : Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 =ᵐ[volume] Ioo (-1 : ℝ) 1 := by
      have hsub : Ioo (-1 : ℝ) 1 \ {0} = Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 := by
        ext s; simp only [mem_sdiff, mem_Ioo, mem_singleton_iff, mem_union]
        constructor
        · rintro ⟨⟨h1, h2⟩, h0⟩
          rcases lt_or_gt_of_ne h0 with h | h
          · exact Or.inl ⟨h1, h⟩
          · exact Or.inr ⟨h, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨⟨h1, by linarith⟩, h2.ne⟩
          · exact ⟨⟨by linarith, h2⟩, h1.ne'⟩
      rw [← hsub]
      exact sdiff_ae_eq_self.mpr (by simp)
    have hsub_int : IntegrableOn (fun s : ℝ => (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * s ^ (2 * n))
        (Ioo 0 1) := by
      have h1 := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
        (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
        (fun s _ => (hasDerivAt_pow 2 s).hasDerivWithinAt)
        (fun x hx y hy hxy => by nlinarith [mem_Ioo.mp hx, mem_Ioo.mp hy])
        (fun t : ℝ => t ^ ((n : ℝ) + 1 / 2 - 1) * (1 - t) ^ (((d : ℝ) - 1) / 2 - 1))).mp
        (by rw [himg]; exact hbeta.1)
      have h1' : IntegrableOn (fun s : ℝ => (1 / 2 : ℝ) *
          (((2 : ℕ) : ℝ) * s ^ (2 - 1)) •
            ((s ^ 2) ^ ((n : ℝ) + 1 / 2 - 1) * (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2 - 1))) (Ioo 0 1) :=
        h1.const_mul (1 / 2 : ℝ)
      refine h1'.congr_fun (fun s hs => ?_) measurableSet_Ioo
      simp only [smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      have hs0 : 0 < s := hs.1
      have hpow : (s ^ 2) ^ ((n : ℝ) + 1 / 2 - 1) = s ^ (2 * n) / s := by
        have heq : (n : ℝ) + 1 / 2 - 1 = (n : ℝ) - 1 / 2 := by ring
        rw [heq, Real.rpow_sub (sq_pos_of_pos hs0), Real.rpow_natCast, ← pow_mul,
          ← Real.sqrt_eq_rpow, Real.sqrt_sq hs0.le]
      have hd_exp : ((d : ℝ) - 1) / 2 - 1 = ((d : ℝ) - 3) / 2 := by ring
      rw [hpow, hd_exp]
      field_simp [hs0.ne']
    have hsub_neg : IntegrableOn (fun s : ℝ => (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * s ^ (2 * n))
        (Ioo (-1 : ℝ) 0) := by
      have h1 : IntegrableOn (fun s : ℝ => (1 - (-s) ^ 2) ^ (((d : ℝ) - 3) / 2) * (-s) ^ (2 * n))
          ((fun x : ℝ => -x) ⁻¹' Ioo (0 : ℝ) 1) :=
        ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding).mpr hsub_int
      have hpre : (fun x : ℝ => -x) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 0 := by
        ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
      rw [hpre] at h1
      refine h1.congr_fun (fun s _ => ?_) measurableSet_Ioo
      simp [Even.neg_pow (even_two_mul n)]
    rw [← setIntegral_congr_set hunion,
      setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm h1.2 h2.1)
        measurableSet_Ioo hsub_neg hsub_int]
  have hsym : ∫ s in Ioo (-1 : ℝ) 0, (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * s ^ (2 * n) =
      ∫ s in Ioo (0 : ℝ) 1, (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * s ^ (2 * n) := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
      ← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only
    have hmem : -s ∈ Ioo (-1 : ℝ) 0 ↔ s ∈ Ioo (0 : ℝ) 1 := by
      simp only [mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem (hmem.mpr hs), indicator_of_mem hs, neg_sq,
        Even.neg_pow (even_two_mul n)]
    · rw [indicator_of_notMem (mt hmem.mp hs), indicator_of_notMem hs]
  rw [hsplit, hsym, ← two_mul]
  conv_rhs => rw [← himg]
  rw [integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun s _ => (hasDerivAt_pow 2 s).hasDerivWithinAt)
    (fun x hx y hy hxy => by nlinarith [mem_Ioo.mp hx, mem_Ioo.mp hy])]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  simp only [smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hs0 : 0 < s := hs.1
  have hpow : (s ^ 2) ^ ((n : ℝ) + 1 / 2 - 1) = s ^ (2 * n) / s := by
    have heq : (n : ℝ) + 1 / 2 - 1 = (n : ℝ) - 1 / 2 := by ring
    rw [heq, Real.rpow_sub (sq_pos_of_pos hs0), Real.rpow_natCast, ← pow_mul,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hs0.le]
  have hd_exp : ((d : ℝ) - 1) / 2 - 1 = ((d : ℝ) - 3) / 2 := by ring
  rw [hpow, hd_exp]
  field_simp [hs0.ne']

lemma betaWeight_integrableOn {d : ℕ} (hd : 2 ≤ d) :
    IntegrableOn (fun s : ℝ => (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)) (Ioo (-1 : ℝ) 1) := by
  have hd1 : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hbeta := realBetaIntegral (a := (1 : ℝ) / 2) (b := ((d : ℝ) - 1) / 2)
    (by positivity) hd1
  have himg : (fun s : ℝ => s ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext y; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨s, ⟨h0, h1⟩, rfl⟩; exact ⟨sq_pos_of_pos h0, by nlinarith⟩
    · intro ⟨h0, h1⟩
      exact ⟨Real.sqrt y, ⟨Real.sqrt_pos.mpr h0, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using h1)⟩,
        Real.sq_sqrt h0.le⟩
  have hpos : IntegrableOn (fun s : ℝ => (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)) (Ioo 0 1) := by
    have h1 := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
      (fun s _ => (hasDerivAt_pow 2 s).hasDerivWithinAt)
      (fun x hx y hy hxy => by nlinarith [mem_Ioo.mp hx, mem_Ioo.mp hy])
      (fun t : ℝ => t ^ ((1 : ℝ) / 2 - 1) * (1 - t) ^ (((d : ℝ) - 1) / 2 - 1))).mp
      (by rw [himg]; exact hbeta.1)
    have h1' : IntegrableOn (fun s : ℝ => (1 / 2 : ℝ) *
        (((2 : ℕ) : ℝ) * s ^ (2 - 1)) •
          ((s ^ 2) ^ ((1 : ℝ) / 2 - 1) * (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2 - 1))) (Ioo 0 1) :=
      h1.const_mul (1 / 2 : ℝ)
    refine h1'.congr_fun (fun s hs => ?_) measurableSet_Ioo
    simp only [smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have hs0 : 0 < s := hs.1
    have hpow : (s ^ 2) ^ ((1 : ℝ) / 2 - 1) = s⁻¹ := by
      have h : (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) := by norm_num
      rw [h, Real.rpow_neg (sq_nonneg s), ← Real.sqrt_eq_rpow, Real.sqrt_sq hs0.le]
    have hd_exp : ((d : ℝ) - 1) / 2 - 1 = ((d : ℝ) - 3) / 2 := by ring
    rw [hpow, hd_exp]
    field_simp [hs0.ne']
  have hneg : IntegrableOn (fun s : ℝ => (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)) (Ioo (-1 : ℝ) 0) := by
    have h1 : IntegrableOn (fun s : ℝ => (1 - (-s) ^ 2) ^ (((d : ℝ) - 3) / 2))
        ((fun x : ℝ => -x) ⁻¹' Ioo (0 : ℝ) 1) :=
      ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding).mpr hpos
    have hpre : (fun x : ℝ => -x) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 0 := by
      ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    rw [hpre] at h1
    refine h1.congr_fun (fun s _ => ?_) measurableSet_Ioo
    simp
  have hunion : Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 =ᵐ[volume] Ioo (-1 : ℝ) 1 := by
    have hsub : Ioo (-1 : ℝ) 1 \ {0} = Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 := by
      ext s; simp only [mem_sdiff, mem_Ioo, mem_singleton_iff, mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, h0⟩
        rcases lt_or_gt_of_ne h0 with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨h1, by linarith⟩, h2.ne⟩
        · exact ⟨⟨by linarith, h2⟩, h1.ne'⟩
    rw [← hsub]
    exact sdiff_ae_eq_self.mpr (by simp)
  exact (hneg.union hpos).congr_set_ae hunion.symm

private lemma beta_exp_term_bound {d : ℕ} (z : ℝ) (m : ℕ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    ‖(1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * ((z * s) ^ m / (Nat.factorial m : ℝ))‖ ≤
      (|z| ^ m / (Nat.factorial m : ℝ)) * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) := by
  have hw_nn : 0 ≤ (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) :=
    Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _
  have hfac : (0 : ℝ) < (Nat.factorial m : ℝ) := (Nat.cast_pos (α := ℝ)).mpr (Nat.factorial_pos m)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul,
    abs_of_nonneg hw_nn, abs_of_pos hfac]
  have hspow : |s| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg s) (abs_le.mpr ⟨hs.1.le, hs.2.le⟩)
  calc (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * ((|z| * |s|) ^ m / (Nat.factorial m : ℝ))
      = (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * (|z| ^ m / (Nat.factorial m : ℝ)) * |s| ^ m := by
        rw [mul_pow]; ring
    _ ≤ (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * (|z| ^ m / (Nat.factorial m : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hspow (by positivity)
    _ = |z| ^ m / (Nat.factorial m : ℝ) * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) := by ring

private lemma beta_odd_integral_zero (d : ℕ) (z : ℝ) (n : ℕ) :
    ∫ s in Ioo (-1 : ℝ) 1,
      (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * ((z * s) ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ)) = 0 := by
  have hneg : ∫ s in Ioo (-1 : ℝ) 1,
      (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * ((z * s) ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ)) =
    -(∫ s in Ioo (-1 : ℝ) 1,
      (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * ((z * s) ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ))) := by
    rw [← integral_neg, ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
      ← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only
    have hmem : -s ∈ Ioo (-1 : ℝ) 1 ↔ s ∈ Ioo (-1 : ℝ) 1 := by
      simp only [mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    by_cases hs : s ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem (hmem.mpr hs), indicator_of_mem hs, neg_sq, mul_neg,
        Odd.neg_pow ⟨n, rfl⟩, neg_div, mul_neg]
    · rw [indicator_of_notMem (mt hmem.mp hs), indicator_of_notMem hs]
  linarith

private lemma beta_even_integral_val {d : ℕ} (hd : 2 ≤ d) (z : ℝ) (n : ℕ) :
    (Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2))) *
      ∫ s in Ioo (-1 : ℝ) 1,
        (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * ((z * s) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) =
    sphCoeff d n / (Nat.factorial (2 * n) : ℝ) * z ^ (2 * n) := by
  have hd1 : 1 ≤ d := by omega
  have hd_half : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hpull : ∫ s in Ioo (-1 : ℝ) 1,
      (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * ((z * s) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) =
    (z ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) *
      ∫ s in Ioo (-1 : ℝ) 1, (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * s ^ (2 * n) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
    rw [mul_pow]; ring
  rw [hpull, betaMoment_symm hd n, sphCoeff_eq_gamma_ratio hd1 n, Real.Gamma_one_half_eq]
  have hG1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hGd : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGd1 : Real.Gamma (((d : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd_half).ne'
  have hGnd : Real.Gamma ((n : ℝ) + (d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hG1, hGd, hGd1, hGnd]

/-- Beta-integral representation of `sphMGF d z` for `d ≥ 2`. -/
theorem sphMGF_eq_betaIntegral {d : ℕ} (hd : 2 ≤ d) (z : ℝ) :
    sphMGF d z =
      (Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2))) *
        ∫ s in Ioo (-1 : ℝ) 1, (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * Real.exp (z * s) := by
  have hd1 : 1 ≤ d := by omega
  have hw_int := betaWeight_integrableOn hd
  set C : ℝ := Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2))
  let F : ℕ → ℝ → ℝ := fun N s =>
    (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * ∑ m ∈ Finset.range (2 * N), (z * s) ^ m / (Nat.factorial m : ℝ)
  have hterm_int : ∀ m : ℕ, IntegrableOn
      (fun s : ℝ => (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * ((z * s) ^ m / (Nat.factorial m : ℝ)))
      (Ioo (-1 : ℝ) 1) := fun m =>
    (hw_int.const_mul (|z| ^ m / (Nat.factorial m : ℝ))).mono'
      (hw_int.aestronglyMeasurable.mul (by fun_prop))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact beta_exp_term_bound z m hs)
  have hF_eval : ∀ N : ℕ,
      C * ∫ s in Ioo (-1 : ℝ) 1, F N s =
        ∑ n ∈ Finset.range N, sphCoeff d n / (Nat.factorial (2 * n) : ℝ) * z ^ (2 * n) := by
    intro N
    have hsum : ∀ s : ℝ, F N s =
        ∑ m ∈ Finset.range (2 * N), (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * ((z * s) ^ m / (Nat.factorial m : ℝ)) :=
      fun s => by dsimp only [F]; rw [Finset.mul_sum]
    simp_rw [hsum]
    rw [integral_finsetSum _ fun m _ => hterm_int m, Finset.mul_sum]
    clear hsum
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ, beta_odd_integral_zero d z N, mul_zero, add_zero,
        beta_even_integral_val hd z N]
  have hbound : ∀ N : ℕ, ∀ᵐ s ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
      ‖F N s‖ ≤ (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * Real.exp |z| := by
    intro N
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hw_nn : 0 ≤ (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) := Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _
    have hs1 : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
    dsimp only [F]
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw_nn]
    refine mul_le_mul_of_nonneg_left ?_ hw_nn
    calc ‖∑ m ∈ Finset.range (2 * N), (z * s) ^ m / (Nat.factorial m : ℝ)‖
        ≤ ∑ m ∈ Finset.range (2 * N), ‖(z * s) ^ m / (Nat.factorial m : ℝ)‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range (2 * N), |z| ^ m / (Nat.factorial m : ℝ) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
          rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul,
            abs_of_pos hfac_pos, mul_pow]
          have hsp : |s| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg s) hs1
          have hfac : (0 : ℝ) ≤ (Nat.factorial m : ℝ) := Nat.cast_nonneg _
          exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg (abs_nonneg z) m]) hfac
      _ ≤ Real.exp |z| := Real.sum_le_exp_of_nonneg (abs_nonneg z) (2 * N)
  have hlim : ∀ᵐ s ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
      Filter.Tendsto (fun N : ℕ => F N s) Filter.atTop
        (nhds ((1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * Real.exp (z * s))) := by
    refine ae_of_all _ fun s => ?_
    have hseries : Filter.Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, (z * s) ^ m / (Nat.factorial m : ℝ))
        Filter.atTop (nhds (Real.exp (z * s))) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (z * s)).tendsto_sum_nat
    have hsub : Filter.Tendsto (fun N : ℕ => 2 * N) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    exact tendsto_const_nhds.mul (hseries.comp hsub)
  have ht_int : Filter.Tendsto (fun N : ℕ => C * ∫ s in Ioo (-1 : ℝ) 1, F N s) Filter.atTop
      (nhds (C * ∫ s in Ioo (-1 : ℝ) 1, (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * Real.exp (z * s))) := by
    refine tendsto_const_nhds.mul ?_
    exact tendsto_integral_of_dominated_convergence
      (fun s => (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * Real.exp |z|)
      (fun N => hw_int.aestronglyMeasurable.mul (by fun_prop))
      (hw_int.mul_const (Real.exp |z|))
      hbound hlim
  have ht_lhs : Filter.Tendsto (fun N : ℕ => C * ∫ s in Ioo (-1 : ℝ) 1, F N s) Filter.atTop
      (nhds (sphMGF d z)) := by
    simp_rw [hF_eval]
    exact (summable_sphMGF_term hd1 z).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique ht_lhs ht_int

/-- Equation (1.6) of `proof.md`: exact 1D radial integral formula for `stdBallMass d a R`. -/
theorem stdBallMass_eq_integral {d : ℕ} (hd : 1 ≤ d) (a : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    stdBallMass d a R =
      (2 / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))) *
        ∫ r in (0 : ℝ)..R, r ^ (d - 1) * Real.exp (-(r ^ 2 + a ^ 2) / 2) * sphMGF d (a * r) := by
  cases d with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      -- d = 1
      have hmp : MeasurePreserving (fun x : Fin 1 → ℝ => x 0) (stdGauss 1) (gaussianReal 0 1) := by
        unfold stdGauss; exact measurePreserving_eval _ 0
      have hset : closedBallE (fun i : Fin 1 => if i.1 = 0 then a else 0) R =
          (fun x : Fin 1 → ℝ => x 0) ⁻¹' Icc (a - R) (a + R) := by
        ext x
        simp only [closedBallE, Set.mem_ofPred_eq, normSq, Fin.sum_univ_one, Pi.sub_apply,
          Fin.val_zero, ite_true, mem_preimage, mem_Icc]
        rw [sq_le_sq, abs_of_nonneg hR, abs_le]
        constructor <;> intro h <;> constructor <;> linarith
      unfold stdBallMass
      rw [hset, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Icc, hmp.map_eq,
        gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Icc]
      have hint_pdf : IntegrableOn (gaussianPDFReal 0 1) (Icc (a - R) (a + R)) := by
        have hc : Continuous (gaussianPDFReal 0 1) := by
          unfold gaussianPDFReal; fun_prop
        exact hc.integrableOn_Icc
      simp only [gaussianPDF]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_pdf
          (ae_of_all _ fun _ => gaussianPDFReal_nonneg _ _ _),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ => gaussianPDFReal_nonneg _ _ _),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      have hshift : ∫ x in (a - R)..(a + R), gaussianPDFReal 0 1 x =
          ∫ u in (-R)..R, gaussianPDFReal 0 1 (a + u) := by
        have h := intervalIntegral.integral_comp_add_left (gaussianPDFReal 0 1) a (a := -R) (b := R)
        rw [show a + -R = a - R by ring] at h
        exact h.symm
      rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals
          (b := 0) (by unfold gaussianPDFReal; exact Continuous.intervalIntegrable (by fun_prop) _ _)
          (by unfold gaussianPDFReal; exact Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hleft : ∫ u in (-R)..0, gaussianPDFReal 0 1 (a + u) =
          ∫ r in (0 : ℝ)..R, gaussianPDFReal 0 1 (a - r) := by
        have h := intervalIntegral.integral_comp_neg (fun u => gaussianPDFReal 0 1 (a + u)) (a := 0) (b := R)
        simpa [sub_eq_add_neg] using h.symm
      rw [hleft, ← intervalIntegral.integral_add
          (by unfold gaussianPDFReal; exact Continuous.intervalIntegrable (by fun_prop) _ _)
          (by unfold gaussianPDFReal; exact Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hd1_cast : ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
      rw [hd1_cast]
      simp only [Nat.sub_self, pow_zero, one_mul, Real.Gamma_one_half_eq]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      rw [show sphMGF (0 + 1) (a * r) = Real.cosh (a * r) from sphMGF_one (a * r), Real.cosh_eq]
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      have hpow2 : (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
      rw [hpow2, Real.sqrt_mul zero_le_two]
      have he1 : Real.exp (-(a - r) ^ 2 / 2) = Real.exp (-(r ^ 2 + a ^ 2) / 2) * Real.exp (a * r) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(a + r) ^ 2 / 2) = Real.exp (-(r ^ 2 + a ^ 2) / 2) * Real.exp (-(a * r)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he1, he2]
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    | succ k =>
      -- d = k + 2 ≥ 2
      set d : ℕ := k + 2
      have hd2 : 2 ≤ d := by omega
      have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin d => ℝ) 0)
          (stdGauss d) ((gaussianReal 0 1).prod (stdGauss (k + 1))) := by
        unfold stdGauss
        exact measurePreserving_piFinSuccAbove _ 0
      let Φ : (Fin d → ℝ) → ℝ × ℝ :=
        (Prod.map id (normSq (d := k + 1))) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin d => ℝ) 0)
      have hm_prod : Measurable (Prod.map (id : ℝ → ℝ) (normSq (d := k + 1))) := by
        unfold normSq; fun_prop
      have hm_eq : Measurable (MeasurableEquiv.piFinSuccAbove (fun _ : Fin d => ℝ) 0) :=
        (MeasurableEquiv.piFinSuccAbove _ 0).measurable
      have hΦ_meas : Measurable Φ := hm_prod.comp hm_eq
      have hΦ_map : (stdGauss d).map Φ =
          (gaussianReal 0 1).prod (gammaMeasure (((k + 1 : ℕ) : ℝ) / 2) (1 / 2)) := by
        change (stdGauss d).map
          ((Prod.map (id : ℝ → ℝ) (normSq (d := k + 1))) ∘
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin d => ℝ) 0)) = _
        have hm_nsq : Measurable (normSq (d := k + 1)) := by unfold normSq; fun_prop
        rw [← Measure.map_map hm_prod hm_eq, hmp.map_eq,
          ← Measure.map_prod_map _ _ measurable_id hm_nsq,
          Measure.map_id, stdGauss_map_normSq_eq_gammaMeasure (k + 1) (by omega)]
      let S : Set (ℝ × ℝ) := { p | (p.1 - a) ^ 2 + p.2 ≤ R ^ 2 }
      have hS_meas : MeasurableSet S := (isClosed_le (by fun_prop) continuous_const).measurableSet
      have hpre : closedBallE (fun i : Fin d => if i.1 = 0 then a else 0) R = Φ ⁻¹' S := by
        ext x
        simp only [closedBallE, Set.mem_ofPred_eq, normSq, mem_preimage, S, Φ, Function.comp_apply]
        rw [Fin.sum_univ_succ]
        simp only [Pi.sub_apply, Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero, ite_false,
          sub_zero]
        rfl
      have hgam_prob : IsProbabilityMeasure (gammaMeasure (((k + 1 : ℕ) : ℝ) / 2) (1 / 2)) :=
        isProbabilityMeasure_gammaMeasure (by positivity) (by positivity)
      unfold stdBallMass
      rw [hpre, ← Measure.map_apply hΦ_meas hS_meas, hΦ_map]
      -- Evaluate product measure of S via Tonelli + 3 elementary 1D substitutions
      have hprod_eval :
          ((gaussianReal 0 1).prod (gammaMeasure (((k + 1 : ℕ) : ℝ) / 2) (1 / 2))) S =
          ∫⁻ x, (∫⁻ v, S.indicator 1 (x, v) * gammaPDF (((k + 1 : ℕ) : ℝ) / 2) (1 / 2) v) *
            gaussianPDF 0 1 x := by
        have hm_S : Measurable (fun z : ℝ × ℝ => S.indicator (1 : (ℝ × ℝ) → ℝ≥0∞) z) :=
          Measurable.indicator measurable_const hS_meas
        have hm_inner : Measurable fun x : ℝ =>
            ∫⁻ y : ℝ, S.indicator (1 : (ℝ × ℝ) → ℝ≥0∞) (x, y)
              ∂gammaMeasure (((k + 1 : ℕ) : ℝ) / 2) (1 / 2) := hm_S.lintegral_prod_right'
        rw [← lintegral_indicator_one hS_meas, lintegral_prod _ hm_S.aemeasurable,
          gaussianReal_of_var_ne_zero 0 one_ne_zero,
          lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 1) hm_inner]
        refine lintegral_congr fun x => ?_
        simp only [Pi.mul_apply]
        rw [mul_comm (gaussianPDF 0 1 x)]
        congr 1
        have hm_v : Measurable fun v : ℝ => S.indicator (1 : (ℝ × ℝ) → ℝ≥0∞) (x, v) :=
          hm_S.comp (measurable_const.prodMk measurable_id)
        rw [gammaMeasure,
          lintegral_withDensity_eq_lintegral_mul volume (measurable_gammaPDF_ennreal _ _) hm_v]
        refine lintegral_congr fun v => ?_
        simp only [Pi.mul_apply]
        rw [mul_comm]
      rw [hprod_eval]
      -- Step 1: translate x = a + u
      rw [← lintegral_add_left_eq_self _ a]
      -- Step 2: for u with |u| < R, translate v = w - u^2
      have hu_ae : (fun u =>
          (∫⁻ v, S.indicator 1 (a + u, v) * gammaPDF (((k + 1 : ℕ) : ℝ) / 2) (1 / 2) v) *
            gaussianPDF 0 1 (a + u)) =ᵐ[volume]
          fun u => ∫⁻ w, if u ^ 2 < w ∧ w < R ^ 2 then
            gaussianPDF 0 1 (a + u) * gammaPDF (((k + 1 : ℕ) : ℝ) / 2) (1 / 2) (w - u ^ 2) else 0 := by
        filter_upwards [(volume.ae_ne R).and (volume.ae_ne (-R))] with u ⟨huR, hunR⟩
        by_cases hu : u ^ 2 < R ^ 2
        · have hm_v : Measurable fun v : ℝ => S.indicator (1 : (ℝ × ℝ) → ℝ≥0∞) (a + u, v) *
              gammaPDF (((k + 1 : ℕ) : ℝ) / 2) (1 / 2) v :=
            ((Measurable.indicator measurable_const hS_meas).comp (measurable_const.prodMk measurable_id)).mul
              (measurable_gammaPDF_ennreal _ _)
          rw [← lintegral_mul_const _ hm_v]
          have htr := lintegral_add_left_eq_self (μ := volume)
            (fun w => S.indicator 1 (a + u, w - u ^ 2) *
              gammaPDF (((k + 1 : ℕ) : ℝ) / 2) (1 / 2) (w - u ^ 2) * gaussianPDF 0 1 (a + u))
            (u ^ 2)
          simp only [add_sub_cancel_left] at htr
          rw [htr]
          refine lintegral_congr_ae ?_
          filter_upwards [(volume.ae_ne (u ^ 2)).and (volume.ae_ne (R ^ 2))] with w ⟨hwu, hwR⟩
          have hmem : (a + u, w - u ^ 2) ∈ S ↔ w ≤ R ^ 2 := by
            simp only [S, Set.mem_ofPred_eq, add_sub_cancel_left]; constructor <;> intro h <;> linarith
          by_cases h1 : u ^ 2 < w ∧ w < R ^ 2
          · have hS1 : (a + u, w - u ^ 2) ∈ S := hmem.mpr h1.2.le
            simp only [h1, and_self, ite_true, hS1, indicator_of_mem, Pi.one_apply, one_mul, mul_comm]
          · simp only [h1, ite_false]
            by_cases hw_lt : w < u ^ 2
            · simp [gammaPDF_of_neg (sub_neg.mpr hw_lt)]
            · have hgt : R ^ 2 < w := by
                have hge : u ^ 2 < w := lt_of_le_of_ne (not_lt.mp hw_lt) hwu.symm
                have hle : R ^ 2 ≤ w := not_lt.mp (fun h => h1 ⟨hge, h⟩)
                exact lt_of_le_of_ne hle hwR.symm
              have hnotS : (a + u, w - u ^ 2) ∉ S := mt hmem.mp (not_le.mpr hgt)
              simp [hnotS]
        · have hgt : R ^ 2 < u ^ 2 := by
            have hge : R ^ 2 ≤ u ^ 2 := not_lt.mp hu
            refine lt_of_le_of_ne hge fun heq => ?_
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq.symm with h1 | h2
            · exact huR h1
            · exact hunR h2
          have hnone : ∀ w : ℝ, ¬ (u ^ 2 < w ∧ w < R ^ 2) := fun w h => by linarith
          simp only [hnone, ite_false, lintegral_zero]
          have hv0 : ∀ᵐ v ∂volume, S.indicator 1 (a + u, v) *
              gammaPDF (((k + 1 : ℕ) : ℝ) / 2) (1 / 2) v = 0 := by
            filter_upwards [volume.ae_ne (0 : ℝ)] with v hv0
            by_cases hv : 0 < v
            · have hnotS : (a + u, v) ∉ S := by
                simp only [S, Set.mem_ofPred_eq, add_sub_cancel_left]; linarith
              simp [hnotS]
            · simp [gammaPDF_of_neg (lt_of_le_of_ne (not_lt.mp hv) hv0)]
          rw [lintegral_congr_ae hv0, lintegral_zero, zero_mul]
      rw [lintegral_congr_ae hu_ae]
      -- Step 3: Tonelli swap (u, w) -> (w, u)
      have hmeas_uw : Measurable (fun p : ℝ × ℝ =>
          if p.1 ^ 2 < p.2 ∧ p.2 < R ^ 2 then
            gaussianPDF 0 1 (a + p.1) * gammaPDF (((k + 1 : ℕ) : ℝ) / 2) (1 / 2) (p.2 - p.1 ^ 2)
          else 0) := by
        refine Measurable.ite ?_ ?_ measurable_const
        · exact (measurableSet_lt (measurable_fst.pow_const 2) measurable_snd).inter
            (measurableSet_lt measurable_snd measurable_const)
        · exact ((measurable_gaussianPDF 0 1).comp (measurable_const.add measurable_fst)).mul
            ((measurable_gammaPDF_ennreal _ _).comp (measurable_snd.sub (measurable_fst.pow_const 2)))
      rw [lintegral_lintegral_swap hmeas_uw.aemeasurable]
      -- Step 4: evaluate inner u-integral for w ∈ (0, R^2) via u = √w * s
      have hw_eval : (fun w => ∫⁻ u, if u ^ 2 < w ∧ w < R ^ 2 then
            gaussianPDF 0 1 (a + u) * gammaPDF (((k + 1 : ℕ) : ℝ) / 2) (1 / 2) (w - u ^ 2)
          else 0) =
          (Ioo 0 (R ^ 2)).indicator (fun w =>
            ENNReal.ofReal ((2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))⁻¹ *
              w ^ (((d : ℝ) - 2) / 2) * Real.exp (-(w + a ^ 2) / 2) * sphMGF d (a * Real.sqrt w))) := by
        ext w
        by_cases hw : w ∈ Ioo (0 : ℝ) (R ^ 2)
        · rw [indicator_of_mem hw]
          have hw0 : 0 < w := hw.1
          have hwR : w < R ^ 2 := hw.2
          have hsw : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw0
          have hu_ind : (fun u => if u ^ 2 < w ∧ w < R ^ 2 then
                gaussianPDF 0 1 (a + u) * gammaPDF (((k + 1 : ℕ) : ℝ) / 2) (1 / 2) (w - u ^ 2) else 0) =
              (Ioo (-Real.sqrt w) (Real.sqrt w)).indicator
                (fun u => gaussianPDF 0 1 (a + u) * gammaPDF (((k + 1 : ℕ) : ℝ) / 2) (1 / 2) (w - u ^ 2)) := by
            ext u
            have hiff : u ^ 2 < w ↔ u ∈ Ioo (-Real.sqrt w) (Real.sqrt w) := by
              rw [mem_Ioo, ← abs_lt, ← Real.sqrt_sq_eq_abs, Real.sqrt_lt_sqrt_iff (sq_nonneg u)]
            by_cases hu : u ^ 2 < w
            · simp [hu, hwR, hiff.mp hu]
            · simp [hu, mt hiff.mpr hu]
          rw [hu_ind, lintegral_indicator measurableSet_Ioo]
          have himg_s : (fun s : ℝ => Real.sqrt w * s) '' Ioo (-1 : ℝ) 1 =
              Ioo (-Real.sqrt w) (Real.sqrt w) := by
            ext u; simp only [mem_image, mem_Ioo]
            constructor
            · rintro ⟨s, ⟨h1, h2⟩, rfl⟩; exact ⟨by nlinarith, by nlinarith⟩
            · intro ⟨h1, h2⟩
              exact ⟨u / Real.sqrt w, ⟨(lt_div_iff₀ hsw).mpr (by linarith),
                (div_lt_iff₀ hsw).mpr (by linarith)⟩, mul_div_cancel₀ u hsw.ne'⟩
          rw [← himg_s, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo
            (fun s _ => by simpa using ((hasDerivAt_id s).const_mul (Real.sqrt w)).hasDerivWithinAt)
            (fun _ _ _ _ h => mul_le_mul_of_nonneg_left h hsw.le)]
          have hfac_eq : ∀ s ∈ Ioo (-1 : ℝ) 1,
              ENNReal.ofReal (Real.sqrt w) *
                (gaussianPDF 0 1 (a + Real.sqrt w * s) *
                  gammaPDF (((k + 1 : ℕ) : ℝ) / 2) (1 / 2) (w - (Real.sqrt w * s) ^ 2)) =
              ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ *
                ((1 / 2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((k + 1 : ℕ) : ℝ) / 2)) *
                w ^ (((d : ℝ) - 2) / 2) * Real.exp (-(w + a ^ 2) / 2)) *
              ENNReal.ofReal ((1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * Real.exp (-(a * Real.sqrt w) * s)) := by
            intro s hs
            have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
            have hw_sub : w - (Real.sqrt w * s) ^ 2 = w * (1 - s ^ 2) := by
              rw [mul_pow, Real.sq_sqrt hw0.le]; ring
            have hGk1 : 0 < Real.Gamma (((k + 1 : ℕ) : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
            rw [gaussianPDF, gammaPDF_of_nonneg (by rw [hw_sub]; exact mul_nonneg hw0.le h1s.le),
              ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul hsw.le,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [gaussianPDFReal_def, hw_sub]
            simp only [NNReal.coe_one, mul_one, sub_zero]
            have hd_eq : (((k + 1 : ℕ) : ℝ) / 2 - 1) = ((d : ℝ) - 3) / 2 := by
              dsimp only [d]; push_cast; ring
            rw [hd_eq, Real.mul_rpow hw0.le h1s.le]
            have hwpow : Real.sqrt w * w ^ (((d : ℝ) - 3) / 2) = w ^ (((d : ℝ) - 2) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_add hw0]; congr 1; ring
            have hexp : Real.exp (-(a + Real.sqrt w * s) ^ 2 / 2) *
                Real.exp (-(1 / 2 * (w * (1 - s ^ 2)))) =
                Real.exp (-(w + a ^ 2) / 2) * Real.exp (-(a * Real.sqrt w) * s) := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 1
              have hsq : (Real.sqrt w) ^ 2 = w := Real.sq_sqrt hw0.le
              nlinarith [hsq]
            calc Real.sqrt w *
                  ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a + Real.sqrt w * s) ^ 2 / 2) *
                    ((1 / 2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((k + 1 : ℕ) : ℝ) / 2) *
                      (w ^ (((d : ℝ) - 3) / 2) * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)) *
                      Real.exp (-(1 / 2 * (w * (1 - s ^ 2))))))
                = (Real.sqrt (2 * Real.pi))⁻¹ *
                    ((1 / 2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((k + 1 : ℕ) : ℝ) / 2)) *
                    (Real.sqrt w * w ^ (((d : ℝ) - 3) / 2)) *
                    (Real.exp (-(a + Real.sqrt w * s) ^ 2 / 2) *
                      Real.exp (-(1 / 2 * (w * (1 - s ^ 2))))) *
                    (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) := by ring
              _ = _ := by rw [hwpow, hexp]; ring
          rw [setLIntegral_congr_fun measurableSet_Ioo hfac_eq,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          have hint_exp : IntegrableOn
              (fun s : ℝ => (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * Real.exp (-(a * Real.sqrt w) * s))
              (Ioo (-1 : ℝ) 1) := by
            refine ((betaWeight_integrableOn hd2).const_mul (Real.exp |a * Real.sqrt w|)).mono'
              (by fun_prop) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _),
              abs_of_pos (Real.exp_pos _)]
            have hle : -(a * Real.sqrt w) * s ≤ |a * Real.sqrt w| := by
              calc -(a * Real.sqrt w) * s ≤ |-(a * Real.sqrt w) * s| := le_abs_self _
                _ = |a * Real.sqrt w| * |s| := by rw [abs_mul, abs_neg]
                _ ≤ |a * Real.sqrt w| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hs.1.le, hs.2.le⟩) (abs_nonneg _)
                _ = |a * Real.sqrt w| := mul_one _
            calc (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * Real.exp (-(a * Real.sqrt w) * s)
                ≤ (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * Real.exp |a * Real.sqrt w| :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle)
                    (Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _)
              _ = _ := mul_comm _ _
          rw [← ofReal_integral_eq_lintegral_ofReal hint_exp
            (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
              mul_nonneg (Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _) (Real.exp_pos _).le)]
          have hmgf := sphMGF_eq_betaIntegral hd2 (-(a * Real.sqrt w))
          rw [sphMGF_neg] at hmgf
          have hGd : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
          have hGd1 : 0 < Real.Gamma (((d : ℝ) - 1) / 2) := by
            have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
            exact Real.Gamma_pos_of_pos (by linarith)
          have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
          have hint_eq : ∫ s in Ioo (-1 : ℝ) 1,
              (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * Real.exp (-(a * Real.sqrt w) * s) =
              (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2) / Real.Gamma ((d : ℝ) / 2)) *
                sphMGF d (a * Real.sqrt w) := by
            set I := ∫ s in Ioo (-1 : ℝ) 1,
              (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) * Real.exp (-(a * Real.sqrt w) * s)
            rw [hmgf]; field_simp [hGd.ne', hGd1.ne', hspi.ne']
          rw [hint_eq, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hk1 : (((k + 1 : ℕ) : ℝ) / 2) = ((d : ℝ) - 1) / 2 := by
            dsimp only [d]; push_cast; ring
          rw [hk1, Real.sqrt_mul zero_le_two, mul_inv, one_div, Real.inv_rpow zero_le_two]
          have h2pow : (Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ (((d : ℝ) - 1) / 2))⁻¹ =
              ((2 : ℝ) ^ ((d : ℝ) / 2))⁻¹ := by
            rw [← mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_add zero_lt_two]
            congr 2; ring
          calc (Real.sqrt 2)⁻¹ * (Real.sqrt Real.pi)⁻¹ *
                (((2 : ℝ) ^ (((d : ℝ) - 1) / 2))⁻¹ / Real.Gamma (((d : ℝ) - 1) / 2)) *
                w ^ (((d : ℝ) - 2) / 2) * Real.exp (-(w + a ^ 2) / 2) *
                (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2) / Real.Gamma ((d : ℝ) / 2) *
                  sphMGF d (a * Real.sqrt w))
              = ((Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ (((d : ℝ) - 1) / 2))⁻¹) *
                ((Real.sqrt Real.pi)⁻¹ * Real.sqrt Real.pi) *
                (Real.Gamma (((d : ℝ) - 1) / 2) / Real.Gamma (((d : ℝ) - 1) / 2)) *
                (Real.Gamma ((d : ℝ) / 2))⁻¹ *
                w ^ (((d : ℝ) - 2) / 2) * Real.exp (-(w + a ^ 2) / 2) * sphMGF d (a * Real.sqrt w) := by ring
            _ = _ := by
                rw [h2pow, inv_mul_cancel₀ hspi.ne', div_self hGd1.ne', mul_one, mul_one, mul_inv]
        · rw [indicator_of_notMem hw]
          have hnone : ∀ u : ℝ, ¬ (u ^ 2 < w ∧ w < R ^ 2) := by
            intro u ⟨h1, h2⟩
            exact hw ⟨lt_of_le_of_lt (sq_nonneg u) h1, h2⟩
          simp [hnone]
      rw [hw_eval, lintegral_indicator measurableSet_Ioo]
      -- Step 5: change variable w = r^2 on Ioo 0 R
      have himg_r : (fun r : ℝ => r ^ 2) '' Ioo (0 : ℝ) R = Ioo (0 : ℝ) (R ^ 2) := by
        ext w; simp only [mem_image, mem_Ioo]
        constructor
        · rintro ⟨r, ⟨h0, hR'⟩, rfl⟩; exact ⟨sq_pos_of_pos h0, by nlinarith⟩
        · intro ⟨h0, hR'⟩
          have hRpos : 0 < R := by nlinarith
          exact ⟨Real.sqrt w, ⟨Real.sqrt_pos.mpr h0,
            by rw [Real.sqrt_lt' hRpos]; exact hR'⟩, Real.sq_sqrt h0.le⟩
      rw [← himg_r, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo
        (fun r _ => (hasDerivAt_pow 2 r).hasDerivWithinAt)
        (fun x hx y hy hxy => by nlinarith [mem_Ioo.mp hx, mem_Ioo.mp hy])]
      have hterm_r : ∀ r ∈ Ioo (0 : ℝ) R,
          ENNReal.ofReal ((2 : ℕ) * r ^ (2 - 1)) *
            ENNReal.ofReal ((2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))⁻¹ *
              (r ^ 2) ^ (((d : ℝ) - 2) / 2) * Real.exp (-(r ^ 2 + a ^ 2) / 2) *
                sphMGF d (a * Real.sqrt (r ^ 2))) =
          ENNReal.ofReal ((2 / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))) *
            (r ^ (d - 1) * Real.exp (-(r ^ 2 + a ^ 2) / 2) * sphMGF d (a * r))) := by
        intro r hr
        have hr0 : 0 < r := hr.1
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        rw [← ENNReal.ofReal_mul (by positivity), Real.sqrt_sq hr0.le]
        congr 1
        have hrpow : r * (r ^ 2) ^ (((d : ℝ) - 2) / 2) = r ^ (d - 1) := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le, Nat.cast_ofNat]
          have heq : (2 : ℝ) * (((d : ℝ) - 2) / 2) = ((k : ℝ)) := by
            change 2 * ((((k + 2 : ℕ) : ℝ) - 2) / 2) = (k : ℝ); push_cast; ring
          rw [heq, Real.rpow_natCast]
          change r * r ^ k = r ^ (k + 1)
          rw [pow_succ']
        calc 2 * r * ((2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))⁻¹ *
              (r ^ 2) ^ (((d : ℝ) - 2) / 2) * Real.exp (-(r ^ 2 + a ^ 2) / 2) * sphMGF d (a * r))
            = (2 / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))) *
              ((r * (r ^ 2) ^ (((d : ℝ) - 2) / 2)) * Real.exp (-(r ^ 2 + a ^ 2) / 2) * sphMGF d (a * r)) := by ring
          _ = _ := by rw [hrpow]
      rw [setLIntegral_congr_fun measurableSet_Ioo hterm_r]
      have hcont_mgf : Continuous (sphMGF d) := by
        refine continuous_iff_continuousAt.mpr fun z₀ => ?_
        have hsum_z0 : Summable fun n : ℕ => (|z₀| + 1) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) := by
          have hexp0 : Summable fun m : ℕ => (|z₀| + 1) ^ m / (Nat.factorial m : ℝ) := by
            simpa [div_eq_mul_inv, mul_comm] using Real.summable_pow_div_factorial (|z₀| + 1)
          exact hexp0.comp_injective (fun _ _ h => by omega)
        have hloc : ContinuousOn (sphMGF d) (Icc (z₀ - 1) (z₀ + 1)) := by
          refine continuousOn_tsum (u := fun n => (|z₀| + 1) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ))
            (fun n => (by fun_prop : Continuous fun z : ℝ =>
              sphCoeff d n / (Nat.factorial (2 * n) : ℝ) * z ^ (2 * n)).continuousOn)
            hsum_z0 (fun n z hz => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
            abs_of_pos (sphCoeff_pos (by omega : 1 ≤ d) n),
            abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
          have hz_le : |z| ≤ |z₀| + 1 := by
            rw [abs_le]; constructor <;> linarith [hz.1, hz.2, neg_abs_le z₀, le_abs_self z₀]
          have hc : sphCoeff d n ≤ 1 := sphCoeff_le_one (by omega : 1 ≤ d) n
          calc sphCoeff d n / (Nat.factorial (2 * n) : ℝ) * |z| ^ (2 * n)
              ≤ 1 / (Nat.factorial (2 * n) : ℝ) * (|z₀| + 1) ^ (2 * n) :=
                mul_le_mul (div_le_div_of_nonneg_right hc (Nat.cast_nonneg _))
                  (pow_le_pow_left₀ (abs_nonneg z) hz_le _) (pow_nonneg (abs_nonneg z) _)
                  (div_nonneg zero_le_one (Nat.cast_nonneg _))
            _ = (|z₀| + 1) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) := by ring
        exact hloc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
      have hint_r : IntegrableOn
          (fun r : ℝ => (2 / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))) *
            (r ^ (d - 1) * Real.exp (-(r ^ 2 + a ^ 2) / 2) * sphMGF d (a * r)))
          (Ioo 0 R) := by
        have hc : Continuous (fun r : ℝ => (2 / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))) *
            (r ^ (d - 1) * Real.exp (-(r ^ 2 + a ^ 2) / 2) * sphMGF d (a * r))) := by
          have : Continuous (fun r : ℝ => sphMGF d (a * r)) := hcont_mgf.comp (continuous_const.mul continuous_id)
          fun_prop
        exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_r
          (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => by
            have h1 : 0 < sphMGF d (a * r) := sphMGF_pos (by omega : 1 ≤ d) _
            have h2 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
            have hr0 : 0 ≤ r := hr.1.le
            positivity),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun r hr => by
          have h1 : 0 < sphMGF d (a * r) := sphMGF_pos (by omega : 1 ≤ d) _
          have h2 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
          have hr0 : 0 ≤ r := hr.1.le
          positivity),
        integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR]

end GaussianAGRS
