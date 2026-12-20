module

public import HighDimensionalNeumannPolya.RawSharpIdentification
public import HighDimensionalNeumannPolya.SharpCappedGain
public import HighDimensionalNeumannPolya.SmoothMomentWindow
public import HighDimensionalNeumannPolya.OriginalPolynomialRelativePaths

/-! Real relative traces for the literal Gaussian-side operator of Section 2. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal Topology ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann FrozenTrial

variable {d : ℕ} {a : ℝ} {f g : ℝ → ℝ}

def rawShellValue (d : ℕ) (a : ℝ) (ξ : Point d) := cutoffM a (shellX d 0 ξ)

theorem continuous_rawShellValue (d : ℕ) (a : ℝ) : Continuous (rawShellValue d a) := by
  have hx := continuous_shellX d 0
  have hk := (cutoffRoot_continuous a).comp hx
  exact ((continuous_const.mul hx).mul (hk.pow 2)).sub ((hk.pow 2).pow 2)

theorem support_rawShellValue (d : ℕ) (ha : 0 < a) :
    HasCompactSupport (rawShellValue d a) := by
  refine HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_positiveShell d 0) ?_
  intro ξ hξ
  apply subset_tsupport
  by_contra he
  have hh : max (shellX d 0 ξ) 0 = 0 := not_ne_iff.mp he
  have hn := (le_max_left (shellX d 0 ξ) 0).trans_eq hh
  exact hξ (by simp [rawShellValue, cutoffM, cutoffH, (regularizedRoot_edgeBounds ha).zero _ hn])

theorem integrable_rawShellValue (d : ℕ) (ha : 0 < a) (hf : Continuous f) (hf₀ : f 0 = 0) :
    Integrable (fun ξ => f (rawShellValue d a ξ)) :=
  (hf.comp (continuous_rawShellValue d a)).integrable_of_hasCompactSupport
    ((support_rawShellValue d ha).comp_left hf₀)

namespace NormalizedDomain

def regularized (X : NormalizedDomain) {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) : ℝ :=
  (operatorTrace (realTestOperator f (rawUntruncatedSquareNumerator X.Ω.domain ha))).re -
    X.Ω.vol * ∫ ξ, f (rawShellValue X.d a ξ)

variable (X : NormalizedDomain)

theorem regularized_eq (ha : 0 < a) (f : ℝ → ℝ) :
    X.regularized ha f =
      (operatorTrace (cfc (fun z : ℂ => complexifiedRealTest f z.re)
        (rawUntruncatedSquareNumerator X.Ω.domain ha)) -
        (X.Ω.vol : ℂ) * ∫ ξ, complexifiedRealTest f (rawShellValue X.d a ξ)).re := by
  simp only [regularized, complexifiedRealTest, realTestOperator, integral_complex_ofReal,
    ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re]

theorem original_relative_eq (ha : 0 < a) (f : ℝ → ℝ) (κ : ℝ) :
    (originalTestRelativeTrace X.Ω.domain (rawUntruncatedSquareNumerator X.Ω.domain ha)
      (fun ξ => cutoffM a (shellX X.d 0 ξ)) f κ).re =
        X.regularized ha (rescaledRealTest f κ) := by
  rw [regularized_eq]
  rfl

theorem regularized_sub (ha : 0 < a) (hf : Continuous f) (hg : Continuous g)
    (hf₀ : ∀ᶠ x in 𝓝 0, f x = 0) (hg₀ : ∀ᶠ x in 𝓝 0, g x = 0) :
    X.regularized ha (f - g) = X.regularized ha f - X.regularized ha g := by
  have hQ := rawUntruncatedSquareNumerator_isTraceClass X.Ω.domain X.Ω.volume_lt_top ha
  have hA := rawUntruncatedSquareNumerator_selfAdjoint X.Ω.domain ha
  unfold regularized
  rw [show f - g = fun x => f x - g x from rfl, realTestOperator_sub hf hg,
    operatorTrace_sub (realTestOperator_isTraceClass hQ hA hf hf₀)
      (realTestOperator_isTraceClass hQ hA hg hg₀), Complex.sub_re,
    integral_sub (integrable_rawShellValue X.d ha hf hf₀.self_of_nhds)
      (integrable_rawShellValue X.d ha hg hg₀.self_of_nhds)]
  ring

end NormalizedDomain

end HighDimensionalNeumannPolya
