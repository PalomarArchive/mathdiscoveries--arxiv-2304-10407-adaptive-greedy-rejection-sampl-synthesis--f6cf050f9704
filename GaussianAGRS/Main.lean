/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GaussianAGRS.Defs
public import GaussianAGRS.SphericalMGF
public import GaussianAGRS.RadialMonotonicity
public import GaussianAGRS.Contraction
public import GaussianAGRS.AlgorithmCore
public import GaussianAGRS.IteratedLog
public import GaussianAGRS.EntropyExcess

/-!
# Main Theorems for `GaussianAGRS`

Assembles all eight compared declarations (`C1`–`C4` main theorems and `L5`–`L8`
core structural lemmas) matching `Challenge.lean` and `comparator.json`
verbatim, with zero `sorry`, zero `native_decide`, and standard axioms only.
-/

@[expose] public section

open scoped BigOperators Topology

namespace GaussianAGRS

/-- **C1 (Theorem 1 — Multivariate Rearrangement Convexity, Strict Radial
Monotonicity, Valid Equal-Mass Spherical & 1D Shifted-CDF AGRS, and Exact
Almost-Sure Sampling).** -/
theorem theorem_1_rearrangement_and_correctness
    (d : ℕ) (hd : 1 ≤ d) (σ ρ : ℝ) (hσ : 0 < σ) (hρ : 0 < ρ) :
    (∀ μ₁ μ₂ : Fin d → ℝ, normSq μ₁ < normSq μ₂ →
      ContDiffOn ℝ ⊤ (transferMap d σ ρ μ₂ μ₁) (Set.Ioo 0 (densityPeak d σ ρ μ₁)) ∧
      StrictMonoOn (transferMap d σ ρ μ₂ μ₁) (Set.Ioo 0 (densityPeak d σ ρ μ₁)) ∧
      StrictConvexOn ℝ (Set.Ioo 0 (densityPeak d σ ρ μ₁)) (transferMap d σ ρ μ₂ μ₁) ∧
      ∀ x ∈ Set.Ioo 0 (densityPeak d σ ρ μ₁),
        0 < deriv (deriv (transferMap d σ ρ μ₂ μ₁)) x) ∧
    ((∀ k : ℕ, refLevel d σ ρ k < refLevel d σ ρ (k + 1) ∧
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
          refMass d σ ρ k)) ∧
    (∃ (Rtilde : (Fin d → ℝ) → ℕ → ℝ) (Bball : (Fin d → ℝ) → ℕ → Set (Fin d → ℝ)),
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
          superlevelSet d σ ρ μ (agrsLevel d σ ρ μ j) ⊂ Bball μ (j + 1))) ∧
    (∃ (c : (Fin 1 → ℝ) → ℕ → ℝ) (Bcdf : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ)),
      IsBorelFamily 1 Bcdf ∧
      (∀ j : ℕ, Continuous (fun μ => c μ (j + 1))) ∧
      ∀ μ : Fin 1 → ℝ,
        c μ 1 = 0 ∧
        (∀ j : ℕ, c 0 (j + 1) = 0) ∧
        (∀ j : ℕ, 1 ≤ j → ∀ y ∈ superlevelSet 1 σ ρ 0 (refLevel 1 σ ρ j),
          c μ (j + 1) + proposalCDF1D σ ρ (y 0) ∈ Set.Ioo 0 1) ∧
        (∀ j : ℕ, Bcdf μ (j + 1) =
          shiftedCDFSet σ ρ (c μ (j + 1)) (superlevelSet 1 σ ρ 0 (refLevel 1 σ ρ j))) ∧
        IsCoveringEqualMass 1 σ ρ μ (Bcdf μ) ∧
        (∀ j : ℕ, Bcdf μ (j + 2) ⊆ Bcdf μ (j + 1))) ∧
    (∀ (μ : Fin d → ℝ) (B : ℕ → Set (Fin d → ℝ)), IsCoveringEqualMass d σ ρ μ B →
      agrsLaw d σ ρ B { ω | stopTime d σ ρ μ B ω < ⊤ } = 1 ∧
      (∀ j : ℕ, (agrsLaw d σ ρ B
        { ω | ((j + 1 : ℕ) : ℕ∞) ≤ stopTime d σ ρ μ B ω }).toReal =
        agrsSurvival d σ ρ μ (j + 1)) ∧
      (∀ A : Set (Fin d → ℝ), MeasurableSet A →
        agrsLaw d σ ρ B { ω | outputX d σ ρ μ B ω ∈ A } = targetMeasure d μ ρ A)) :=
  ⟨fun _ _ hμ => theorem_1_part1 hd hσ hρ hμ,
   theorem_1_part2 hd hσ hρ,
   theorem_1_part3 hd hσ hρ,
   theorem_1_part4 hσ hρ,
   fun μ _ hB => theorem_1_part5 hd hσ hρ μ hB⟩

/-- **C2 (Theorem 2 — Exact `d`-Dimensional Geometric Contraction Rate `γ_d`,
Global Affine Runtime Upper Bound, and Sharp Large-Shift Asymptotic Slope `1 / γ_d`).** -/
theorem theorem_2_contraction_and_slope
    (d : ℕ) (hd : 1 ≤ d) (σ ρ : ℝ) (hσ : 0 < σ) (hρ : 0 < ρ) :
    ((∀ k : ℕ, 1 ≤ k →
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
          Filter.Tendsto (fun k : ℕ => Real.exp (gammaRate d * (k : ℝ)) * refMass d σ' ρ' k)
            Filter.atTop (nhds Cstar)) ∧
    ((∀ (μ : Fin d → ℝ) (B : ℕ → Set (Fin d → ℝ)), IsCoveringEqualMass d σ ρ μ B →
        expectedRuntime d σ ρ μ B ≤
          (1 / gammaRate d) * klGauss d σ ρ μ + 3 +
            (1 + Real.exp (-1) + max (Real.log (ballConst d)) 0) / gammaRate d) ∧
      (∀ (μ : Fin 1 → ℝ) (B : ℕ → Set (Fin 1 → ℝ)), IsCoveringEqualMass 1 σ ρ μ B →
        expectedRuntime 1 σ ρ μ B ≤
          (2 / Real.log 3) * klGauss 1 σ ρ μ + 3 + 2 * (1 + Real.exp (-1)) / Real.log 3) ∧
      (∀ D₀ : ℝ, 0 < D₀ → ∃ C : ℝ, 0 < C ∧
        ∀ (σ' ρ' : ℝ), 0 < σ' → 0 < ρ' → ∀ (μ : Fin 1 → ℝ) (B : ℕ → Set (Fin 1 → ℝ)),
          IsCoveringEqualMass 1 σ' ρ' μ B → D₀ ≤ klGauss 1 σ' ρ' μ →
          expectedRuntime 1 σ' ρ' μ B ≤ C * klGauss 1 σ' ρ' μ) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ (μ : Fin 1 → ℝ) (B : ℕ → Set (Fin 1 → ℝ)),
        IsCoveringEqualMass 1 σ ρ μ B →
        expectedRuntime 1 σ ρ μ B ≤ C * klGauss 1 σ ρ μ)) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ (μ : Fin d → ℝ) (B : ℕ → Set (Fin d → ℝ)),
        IsCoveringEqualMass d σ ρ μ B → M ≤ normSq μ →
        |expectedRuntime d σ ρ μ B / klGauss d σ ρ μ - 1 / gammaRate d| < ε) ∧
      StrictAnti (fun n : ℕ => 1 / gammaRate (n + 1)) ∧
      1 / gammaRate 1 = 2 / Real.log 3 ∧
      Filter.Tendsto (fun n : ℕ => 1 / gammaRate (n + 1)) Filter.atTop (nhds 1)) :=
  ⟨theorem_2_part1 hd hσ hρ,
   theorem_2_part2 hd hσ hρ,
   theorem_2_part3 hd hσ hρ⟩

/-- **C3 (Theorem 3 — Uniform Two-Sided Iterated-Logarithm Runtime Law in 1D
Gaussian AGRS, Average-Case RCC Runtime Divergence, Ratio Classification, and
Small-KL Lower Barrier).** -/
theorem theorem_3_iterated_log_law :
    (∀ (σ ρ : ℝ), 0 < σ → 0 < ρ →
      (logStar (1 / noiseRatio σ ρ) : ℤ) - 2 ≤ (crossoverIndex σ ρ : ℤ) ∧
      (crossoverIndex σ ρ : ℤ) ≤ (logStar (1 / noiseRatio σ ρ) : ℤ) + 1) ∧
    (∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ (μ : Fin 1 → ℝ) (B : ℕ → Set (Fin 1 → ℝ)),
      IsCoveringEqualMass 1 σ ρ μ B →
      MeasureTheory.Integrable
        (fun ω => ((stopTime 1 σ ρ μ B ω).toNat : ℝ)) (agrsLaw 1 σ ρ B) ∧
      (logStar (1 / noiseRatio σ ρ) : ℝ) + normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) - 16 <
        expectedRuntime 1 σ ρ μ B ∧
      expectedRuntime 1 σ ρ μ B <
        (logStar (1 / noiseRatio σ ρ) : ℝ) + normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) + 7) ∧
    (∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ),
      IsBorelFamily 1 B → (∀ μ, IsCoveringEqualMass 1 σ ρ μ (B μ)) →
      MeasureTheory.Integrable
        (fun μ => expectedRuntime 1 σ ρ μ (B μ)) (priorMeasure 1 σ) ∧
      (logStar (Real.exp (mutualInfo 1 σ ρ)) : ℝ) - 16 <
        ∫ μ, expectedRuntime 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) ∧
      ∫ μ, expectedRuntime 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) <
        (logStar (Real.exp (mutualInfo 1 σ ρ)) : ℝ) + 8) ∧
    ((∀ (σ ρ : ℕ → ℝ) (μ : ℕ → Fin 1 → ℝ) (B : ℕ → ℕ → Set (Fin 1 → ℝ)),
        (∀ n, 0 < σ n ∧ 0 < ρ n ∧ IsCoveringEqualMass 1 (σ n) (ρ n) (μ n) (B n)) →
        Filter.Tendsto (fun n => klGauss 1 (σ n) (ρ n) (μ n)) Filter.atTop Filter.atTop →
        (∀ θ : ℝ, 0 ≤ θ →
          Filter.Tendsto
            (fun n => normSq (μ n) /
              ((σ n ^ 2 + ρ n ^ 2) * (2 * Real.log (1 / noiseRatio (σ n) (ρ n)))))
            Filter.atTop (nhds θ) →
          Filter.Tendsto
            (fun n => expectedRuntime 1 (σ n) (ρ n) (μ n) (B n) / klGauss 1 (σ n) (ρ n) (μ n))
            Filter.atTop (nhds ((2 / Real.log 3) * (θ / (1 + θ))))) ∧
        (Filter.Tendsto
            (fun n => normSq (μ n) /
              ((σ n ^ 2 + ρ n ^ 2) * (2 * Real.log (1 / noiseRatio (σ n) (ρ n)))))
            Filter.atTop Filter.atTop →
          Filter.Tendsto
            (fun n => expectedRuntime 1 (σ n) (ρ n) (μ n) (B n) / klGauss 1 (σ n) (ρ n) (μ n))
            Filter.atTop (nhds (2 / Real.log 3)))) ∧
      (∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ B : ℕ → Set (Fin 1 → ℝ),
        IsCoveringEqualMass 1 σ ρ 0 B →
        agrsSurvival 1 σ ρ 0 2 / klGauss 1 σ ρ 0 ≤
          (expectedRuntime 1 σ ρ 0 B - 1) / klGauss 1 σ ρ 0) ∧
      (Filter.Tendsto
        (fun t : ℝ => (1 - t) *
          (agrsSurvival 1 (Real.sqrt (1 - t ^ 2)) t 0 2 /
            klGauss 1 (Real.sqrt (1 - t ^ 2)) t 0))
        (nhdsWithin 1 (Set.Iio 1))
        (nhds (Real.sqrt (2 / (Real.pi * Real.exp 1)))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ σ ρ : ℝ, 0 < σ → 0 < ρ → 1 - δ < noiseRatio σ ρ →
          |(1 - noiseRatio σ ρ) * (agrsSurvival 1 σ ρ 0 2 / klGauss 1 σ ρ 0) -
            Real.sqrt (2 / (Real.pi * Real.exp 1))| < ε) ∧
      (∀ C : ℝ, ∃ σ ρ : ℝ, 0 < σ ∧ 0 < ρ ∧ ∀ B : ℕ → Set (Fin 1 → ℝ),
        IsCoveringEqualMass 1 σ ρ 0 B →
        1 + C * klGauss 1 σ ρ 0 < expectedRuntime 1 σ ρ 0 B)) :=
  theorem_3_iterated_log_law_proved

/-- **C4 (Theorem 4 — Uniform Concentration Around `J(t)`, Uniformly Bounded
Marginal Index Entropy `sup H[K] < 4.3` Nats, Exact Four-Term Excess
Decomposition in All Dimensions `d ≥ 1`, and Sharpened Ideal Bound-Mass Cost).** -/
theorem theorem_4_entropy_and_excess_decomposition :
    ((∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ (μ : Fin 1 → ℝ) (B : ℕ → Set (Fin 1 → ℝ)),
        IsCoveringEqualMass 1 σ ρ μ B →
        MeasureTheory.Integrable
          (fun ω => max ((crossoverIndex σ ρ : ℝ) - ((stopTime 1 σ ρ μ B ω).toNat : ℝ)) 0)
          (agrsLaw 1 σ ρ B) ∧
        MeasureTheory.Integrable
          (fun ω => max (((stopTime 1 σ ρ μ B ω).toNat : ℝ) - (crossoverIndex σ ρ : ℝ)) 0)
          (agrsLaw 1 σ ρ B) ∧
        (∫ ω, max ((crossoverIndex σ ρ : ℝ) - ((stopTime 1 σ ρ μ B ω).toNat : ℝ)) 0
          ∂(agrsLaw 1 σ ρ B) < 6) ∧
        (∫ ω, max (((stopTime 1 σ ρ μ B ω).toNat : ℝ) - (crossoverIndex σ ρ : ℝ)) 0
          ∂(agrsLaw 1 σ ρ B) < normSq μ / ((σ ^ 2 + ρ ^ 2) * Real.log 3) + 56 / 10)) ∧
      (∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ),
        IsBorelFamily 1 B → (∀ μ, IsCoveringEqualMass 1 σ ρ μ (B μ)) →
        (∀ μ, MeasureTheory.Integrable
          (fun ω => |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (crossoverIndex σ ρ : ℝ)|)
          (agrsLaw 1 σ ρ (B μ))) ∧
        MeasureTheory.Integrable
          (fun μ => ∫ ω, |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (crossoverIndex σ ρ : ℝ)|
            ∂(agrsLaw 1 σ ρ (B μ)))
          (priorMeasure 1 σ) ∧
        (∫ μ, (∫ ω, |((stopTime 1 σ ρ μ (B μ) ω).toNat : ℝ) - (crossoverIndex σ ρ : ℝ)|
          ∂(agrsLaw 1 σ ρ (B μ))) ∂(priorMeasure 1 σ)) < 126 / 10)) ∧
    ((∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ),
        IsBorelFamily 1 B → (∀ μ, IsCoveringEqualMass 1 σ ρ μ (B μ)) →
        margEntropyK 1 σ ρ B < 43 / 10) ∧
      (∀ BFam : ℝ → ℝ → (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ),
        (∀ σ ρ : ℝ, 0 < σ → 0 < ρ →
          IsBorelFamily 1 (BFam σ ρ) ∧ ∀ μ, IsCoveringEqualMass 1 σ ρ μ (BFam σ ρ μ)) →
        sSup { h : ℝ | ∃ σ ρ : ℝ, 0 < σ ∧ 0 < ρ ∧ h = margEntropyK 1 σ ρ (BFam σ ρ) } <
          43 / 10)) ∧
    (∀ (d : ℕ), 1 ≤ d → ∀ (σ ρ : ℝ), 0 < σ → 0 < ρ →
      (∀ (μ₀ : Fin d → ℝ) (B : ℕ → Set (Fin d → ℝ)), IsCoveringEqualMass d σ ρ μ₀ B →
        (∀ j : ℕ, 0 < pmfK d σ ρ μ₀ B (j + 1)) ∧
        (∀ᵐ ω ∂(agrsLaw d σ ρ B),
          ∃ j : ℕ, stopTime d σ ρ μ₀ B ω = ((j + 1 : ℕ) : ℕ∞) ∧
            algoLevel d σ ρ μ₀ B j < densityRatio σ ρ μ₀ (outputX d σ ρ μ₀ B ω) ∧
            outputX d σ ρ μ₀ B ω ∈ B (j + 1) ∧
            algoSurvival d σ ρ μ₀ B (j + 1) ∈ Set.Ioc 0 1 ∧
            acceptProb d σ ρ μ₀ B (j + 1) (outputX d σ ρ μ₀ B ω) ∈ Set.Ioc 0 1) ∧
        Summable (fun j : ℕ =>
          let p := pmfK d σ ρ μ₀ B (j + 1); if p ≤ 0 then 0 else -p * Real.log p) ∧
        MeasureTheory.Integrable
          (fun ω => -Real.log (proposalMeasure d σ ρ (B (stopTime d σ ρ μ₀ B ω).toNat)).toReal)
          (agrsLaw d σ ρ B) ∧
        Summable (fun j : ℕ => pmfK d σ ρ μ₀ B (j + 1) *
          klMeasures (condOutputLaw d σ ρ μ₀ B (j + 1)) (targetMeasure d μ₀ ρ)) ∧
        MeasureTheory.Integrable
          (fun ω => -Real.log (algoSurvival d σ ρ μ₀ B (stopTime d σ ρ μ₀ B ω).toNat))
          (agrsLaw d σ ρ B) ∧
        MeasureTheory.Integrable
          (fun ω => -Real.log (acceptProb d σ ρ μ₀ B (stopTime d σ ρ μ₀ B ω).toNat
            (outputX d σ ρ μ₀ B ω)))
          (agrsLaw d σ ρ B) ∧
        0 ≤ condMutualInfoXK d σ ρ μ₀ B ∧
        0 < expectedNegLogSurv d σ ρ μ₀ B ∧
        0 < expectedNegLogBeta d σ ρ μ₀ B ∧
        condEntropyK d σ ρ μ₀ B + expectedNegLogMass d σ ρ μ₀ B - klGauss d σ ρ μ₀ =
          condMutualInfoXK d σ ρ μ₀ B + expectedNegLogSurv d σ ρ μ₀ B +
            expectedNegLogBeta d σ ρ μ₀ B) ∧
      (∀ B : (Fin d → ℝ) → ℕ → Set (Fin d → ℝ),
        IsBorelFamily d B → (∀ μ, IsCoveringEqualMass d σ ρ μ (B μ)) →
        Summable (fun j : ℕ =>
          let p := margPmfK d σ ρ B (j + 1); if p ≤ 0 then 0 else -p * Real.log p) ∧
        MeasureTheory.Integrable (fun μ => expectedNegLogMass d σ ρ μ (B μ)) (priorMeasure d σ) ∧
        MeasureTheory.Integrable
          (fun μ => ∑' j : ℕ,
            let p := pmfK d σ ρ μ (B μ) (j + 1)
            let q := margPmfK d σ ρ B (j + 1)
            if p ≤ 0 ∨ q ≤ 0 then 0 else p * Real.log (p / q))
          (priorMeasure d σ) ∧
        MeasureTheory.Integrable (fun μ => condMutualInfoXK d σ ρ μ (B μ)) (priorMeasure d σ) ∧
        MeasureTheory.Integrable (fun μ => expectedNegLogSurv d σ ρ μ (B μ)) (priorMeasure d σ) ∧
        MeasureTheory.Integrable (fun μ => expectedNegLogBeta d σ ρ μ (B μ)) (priorMeasure d σ) ∧
        0 ≤ mutualInfoKMu d σ ρ B ∧
        0 ≤ ∫ μ, condMutualInfoXK d σ ρ μ (B μ) ∂(priorMeasure d σ) ∧
        0 < ∫ μ, expectedNegLogSurv d σ ρ μ (B μ) ∂(priorMeasure d σ) ∧
        0 < ∫ μ, expectedNegLogBeta d σ ρ μ (B μ) ∂(priorMeasure d σ) ∧
        margEntropyK d σ ρ B +
          (∫ μ, expectedNegLogMass d σ ρ μ (B μ) ∂(priorMeasure d σ)) - mutualInfo d σ ρ =
          mutualInfoKMu d σ ρ B +
            (∫ μ, condMutualInfoXK d σ ρ μ (B μ) ∂(priorMeasure d σ)) +
            (∫ μ, expectedNegLogSurv d σ ρ μ (B μ) ∂(priorMeasure d σ)) +
            (∫ μ, expectedNegLogBeta d σ ρ μ (B μ) ∂(priorMeasure d σ)))) ∧
    ((∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ (μ : Fin 1 → ℝ) (B : ℕ → Set (Fin 1 → ℝ)),
        IsCoveringEqualMass 1 σ ρ μ B →
        klGauss 1 σ ρ μ - 22 / 10 < expectedNegLogMass 1 σ ρ μ B ∧
        expectedNegLogMass 1 σ ρ μ B < klGauss 1 σ ρ μ + 55 / 10) ∧
      (∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ B : (Fin 1 → ℝ) → ℕ → Set (Fin 1 → ℝ),
        IsBorelFamily 1 B → (∀ μ, IsCoveringEqualMass 1 σ ρ μ (B μ)) →
        mutualInfo 1 σ ρ - 22 / 10 <
          ∫ μ, expectedNegLogMass 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) ∧
        ∫ μ, expectedNegLogMass 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) <
          mutualInfo 1 σ ρ + 55 / 10 ∧
        mutualInfo 1 σ ρ <
          margEntropyK 1 σ ρ B + ∫ μ, expectedNegLogMass 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) ∧
        margEntropyK 1 σ ρ B + ∫ μ, expectedNegLogMass 1 σ ρ μ (B μ) ∂(priorMeasure 1 σ) <
          mutualInfo 1 σ ρ + 98 / 10)) :=
  theorem_4_entropy_and_excess_decomposition_proved

/-- **L5 (Lemma 5 — Spherical MGF Differential Equation and Riccati Concavity).** -/
theorem lemma_5_spherical_mgf_riccati
    (d : ℕ) (hd : 1 ≤ d) :
    (∀ z : ℝ, 0 < z →
      deriv (deriv (sphMGF d)) z + ((d : ℝ) - 1) / z * deriv (sphMGF d) z = sphMGF d z) ∧
    (sphW d 0 = 0 ∧
      (∀ z : ℝ, sphW d (z ^ 2) = z * (deriv (sphMGF d) z / sphMGF d z)) ∧
      ContDiffOn ℝ ⊤ (fun x => sphF2 d x / sphF1 d x) (Set.Ici 0) ∧
      sphF2 d 0 / sphF1 d 0 = 1 / (d : ℝ) ∧
      deriv (sphW d) 0 = 1 / (d : ℝ) ∧
      deriv (deriv (sphW d)) 0 = -2 / ((d : ℝ) ^ 2 * ((d : ℝ) + 2)) ∧
      ∀ x : ℝ, 0 ≤ x →
        2 * x * deriv (sphW d) x = x - ((d : ℝ) - 2) * sphW d x - (sphW d x) ^ 2) ∧
    (∀ x : ℝ, 0 < x →
      0 < sphW d x ∧ 0 < deriv (sphW d) x ∧ deriv (deriv (sphW d)) x < 0) :=
  lemma_5_spherical_mgf_riccati_proved d hd

/-- **L6 (Lemma 6 — Exact Radius Flow Equation and Concavity of the Squared-Radius Transfer Map).** -/
theorem lemma_6_radius_flow_and_concavity
    (d : ℕ) (hd : 1 ≤ d) :
    ((∀ a : ℝ,
        StrictMonoOn (stdBallMass d a) (Set.Ioi 0) ∧
        ContDiffOn ℝ ⊤ (stdBallMass d a) (Set.Ioi 0) ∧
        Set.BijOn (stdBallMass d a) (Set.Ioi 0) (Set.Ioo 0 1) ∧
        (∀ R : ℝ, 0 < R → stdBallRadius d a (stdBallMass d a R) = R) ∧
        (∀ u ∈ Set.Ioo (0 : ℝ) 1,
          0 < stdBallRadius d a u ∧ stdBallMass d a (stdBallRadius d a u) = u)) ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => stdBallRadius d p.1 p.2)
        (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) ∧
      ∀ (a : ℝ) (u : ℝ), u ∈ Set.Ioo (0 : ℝ) 1 →
        HasDerivAt (fun x => stdBallRadius d x u)
          (deriv (sphMGF d) (a * stdBallRadius d a u) / sphMGF d (a * stdBallRadius d a u)) a) ∧
    (∀ a₁ a₂ : ℝ, 0 ≤ a₁ → a₁ < a₂ →
      ContDiffOn ℝ ⊤ (phiTransfer d a₂ a₁) (Set.Ioi 0) ∧
      ∀ y₁ : ℝ, 0 < y₁ →
        1 < deriv (phiTransfer d a₂ a₁) y₁ ∧
        deriv (deriv (phiTransfer d a₂ a₁)) y₁ < 0) :=
  lemma_6_radius_flow_and_concavity_proved d hd

/-- **L7 (Lemma 7 — Properties of `G_t`, Crossover `J(t)`, and Uniform Post-Crossover Mass Bounds).** -/
theorem lemma_7_post_crossover_mass_bounds :
    (∀ t : ℝ, 0 < t → t < 1 →
      StrictMonoOn (scaledStep t) (Set.Ioi 0) ∧
      ∀ y : ℝ, 0 < y → y ≤ 1 →
        (y ^ 2 / 3) * (1 - (2 / 3) * y ^ 2) ≤ (scaledStep t y) ^ 2) ∧
    (∀ σ ρ : ℝ, 0 < σ → 0 < ρ →
      (∀ k : ℕ, 1 ≤ k → scaledRad σ ρ (k + 1) = scaledStep (noiseRatio σ ρ) (scaledRad σ ρ k)) ∧
      1 ≤ crossoverIndex σ ρ ∧
      1 / Real.sqrt 2 < scaledRad σ ρ (crossoverIndex σ ρ) ∧
      scaledRad σ ρ (crossoverIndex σ ρ) ≤ 2 ∧
      ∀ n : ℕ,
        (3 / 20 : ℝ) * noiseRatio σ ρ * (3 : ℝ) ^ (-(n : ℝ) / 2) <
          refMass 1 σ ρ (crossoverIndex σ ρ + n) ∧
        refMass 1 σ ρ (crossoverIndex σ ρ + n) <
          (8 / 5 : ℝ) * noiseRatio σ ρ * (3 : ℝ) ^ (-(n : ℝ) / 2)) :=
  lemma_7_post_crossover_mass_bounds_proved

/-- **L8 (Lemma 8 — Exact Accepted-Layer `(X, U)` Coupling and Universal 1D Level Bounds).** -/
theorem lemma_8_coupling_and_level_bounds :
    (∀ (d : ℕ), 1 ≤ d → ∀ (σ ρ : ℝ), 0 < σ → 0 < ρ →
      ∀ (μ : Fin d → ℝ) (B : ℕ → Set (Fin d → ℝ)), IsCoveringEqualMass d σ ρ μ B →
        coupleMeasure d μ ρ { p | tildeK d σ ρ μ p < ⊤ } = 1 ∧
        ∀ (j : ℕ) (A : Set (Fin d → ℝ)), MeasurableSet A →
          coupleMeasure d μ ρ { p | tildeK d σ ρ μ p = ((j + 1 : ℕ) : ℕ∞) ∧ p.1 ∈ A } =
            agrsLaw d σ ρ B { ω | stopTime d σ ρ μ B ω = ((j + 1 : ℕ) : ℕ∞) ∧
              outputX d σ ρ μ B ω ∈ A }) ∧
    (∀ (σ ρ : ℝ), 0 < σ → 0 < ρ → ∀ (μ : Fin 1 → ℝ),
      (∀ j : ℕ, agrsLevel 1 σ ρ μ (j + 1) < (33 / 10 : ℝ) / refMass 1 σ ρ j) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ crossoverIndex σ ρ →
        noiseRatio σ ρ * agrsLevel 1 σ ρ μ k ≤
          6 * (3 : ℝ) ^ (-((crossoverIndex σ ρ - k : ℕ) : ℝ) / 2)) ∧
      (∀ k : ℕ, 1 ≤ k →
        noiseRatio σ ρ * agrsLevel 1 σ ρ μ k ≤
          13 * (3 : ℝ) ^ (((k - crossoverIndex σ ρ : ℕ) : ℝ) / 2))) :=
  lemma_8_coupling_and_level_bounds_proved

end GaussianAGRS
