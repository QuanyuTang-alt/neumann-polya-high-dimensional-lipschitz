module

public import HighDimensionalNeumannPolya.DiluteKernelBound
public import HighDimensionalNeumannPolya.DiluteExpansion
public import HighDimensionalNeumannPolya.SpatialCutoffGradientKernel
public import HighDimensionalNeumannPolya.CoordinateKernelSum

/-! Put the three kinds of Fourier coefficients of the cutoff form
into one family, including all first derivatives. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {D : ℝ}
namespace Dilute
variable {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}
  (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
variable {S : Opens (Point d)}

def Supported (Ω S : Opens (Point d)) (f : Point d → ℝ) :=
  ∀ x ∈ (Ω : Set (Point d)), x ∉ (S : Set (Point d)) →
    f x = 0 ∧ _root_.gradient f x = 0

def coeff : Option (Option (Fin d)) → BoundedSymbol (Point d)
  | none => spatialCutoffPositionSymbol hf
  | some none => spatialCutoffQ0Symbol hf hL
  | some (some i) => spatialCutoffQ1Symbol hf hL i

def size (L : ℝ) := 1 + L^2 + L

theorem size_pos (hL : 0 ≤ L) : 0 < size L := by unfold size; positivity

theorem coeff_sq (x : Point d) :
    (∑ i, ‖(coeff hf hL i).symbol x‖^2) = ‖(spatialCutoffPositionSymbol hf).symbol x‖^2 +
      (‖(spatialCutoffQ0Symbol hf hL).symbol x‖^2 + ‖spatialCutoffQ1 Ω f x‖^2) := by
  simp only [Fintype.sum_option,coeff,PiLp.norm_sq_eq_of_L2,spatialCutoffQ1Symbol,
    Complex.norm_real]

theorem coeff_family (hfin : volume (Ω : Set (Point d)) < ∞) (hs : Supported Ω S f) :
    HeatDensityFamily S (size L) (coeff hf hL) := by
  constructor
  · rintro (_|(_|i))
    · exact spatialCutoffPositionSymbol_integrable hf hfin
    · exact (spatialCutoffCoefficientSymbols_integrable hf hL hfin).2.1
    · exact (spatialCutoffCoefficientSymbols_integrable hf hL hfin).2.2 i
  intro x
  rw [coeff_sq]
  by_cases hx : x ∈ (S : Set (Point d))
  · have h₁ : ‖(spatialCutoffPositionSymbol hf).symbol x‖ ≤ 1 :=
      (spatialCutoffPositionSymbol hf).norm_le x
    have h₂ : ‖(spatialCutoffQ0Symbol hf hL).symbol x‖ ≤ L^2 :=
      (spatialCutoffQ0Symbol hf hL).norm_le x
    have h₃ : ‖spatialCutoffQ1 Ω f x‖ ≤ L := by
      refine (hf.coefficient_bounds hL x).2.2.2.1.trans ?_
      by_cases h : x ∈ spatialCutoffDefect Ω f <;> simp [h,hL]
    rw [realIndicator,indicator_of_mem hx,mul_one,size]
    refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)
        (pow_le_pow_left₀ (norm_nonneg _) h₃ 2))).trans ?_
    nlinarith only [hL,sq_nonneg L,mul_nonneg hL (sq_nonneg L)]
  by_cases ho : x ∈ (Ω : Set (Point d))
  · obtain ⟨he,hg⟩ := hs x ho hx
    simp [spatialCutoffPositionSymbol,spatialCutoffQ0Symbol,spatialCutoffQ0,spatialCutoffQ1,
      ho,he,hg,realIndicator,hx]
  simp [spatialCutoffPositionSymbol,spatialCutoffQ0Symbol,spatialCutoffQ0,spatialCutoffQ1,
    ho,realIndicator,hx]

def spectrum (v : Point d) := densitySpectrum (coeff hf hL) v

theorem spectrum_eq (v : Point d) : spectrum hf hL v =
    ‖𝓕 (spatialCutoffPositionSymbol hf).symbol v‖^2 +
      (‖𝓕 (spatialCutoffQ0Symbol hf hL).symbol v‖^2 +
        ∑ i, ‖𝓕 (spatialCutoffQ1Symbol hf hL i).symbol v‖^2) := by
  simp only [spectrum,densitySpectrum,Fintype.sum_option,coeff]

end Dilute
end HighDimensionalNeumannPolya
