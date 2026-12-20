module

public import HighDimensionalNeumannPolya.ConditionalLaw

/-! The joint probability space, with the scalar central penalty
in the first factor. No auxiliary frame enters the outer average. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped NNReal
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann

abbrev PrimarySpace (d : ℕ) := ℝ × Point d
def penaltyLaw := densityLaw (frozenDensity (1/2) (3/2))
instance : IsProbabilityMeasure penaltyLaw := frozenDensity_probability (by norm_num) _

def parametersLaw (d : ℕ) (ε : ℝ≥0) := penaltyLaw.prod (primaryLaw d ε)

variable {d : ℕ} {ε : ℝ≥0}

theorem parametersLaw_probability (d : ℕ) (hε : 0 < (ε:ℝ)) :
    IsProbabilityMeasure (parametersLaw d ε) := by
  let := primaryLaw_probability d hε
  unfold parametersLaw
  infer_instance

theorem penaltyLaw_interval : ∀ᵐ l ∂penaltyLaw, l ∈ Icc (1:ℝ) 2 := by
  filter_upwards [frozenDensity_ae (by norm_num : (0:ℝ)<1/2) (3/2)] with l hl
  constructor <;> linarith [(abs_le.mp hl).1,(abs_le.mp hl).2]

def PrimaryBox (ε : ℝ≥0) (p : PrimarySpace d) : Prop :=
  p.1 ∈ Icc (1:ℝ) 2 ∧ ∀ i : Fin d, |p.2 i| ≤ (ε:ℝ)*decayWeight i.val

theorem parametersLaw_box (d : ℕ) (hε : 0 < (ε:ℝ)) :
    ∀ᵐ p ∂parametersLaw d ε, PrimaryBox ε p := by
  let := primaryLaw_probability d hε
  have h₁ : ∀ᵐ p ∂parametersLaw d ε, p.1 ∈ Icc (1:ℝ) 2 :=
    measurePreserving_fst.quasiMeasurePreserving.ae penaltyLaw_interval
  have h₂ : ∀ᵐ p ∂parametersLaw d ε, ∀ i : Fin d, |p.2 i| ≤ primaryWidths d ε i / 2 :=
    measurePreserving_snd.quasiMeasurePreserving.ae (primaryLaw_box d hε)
  filter_upwards [h₁,h₂] with p h k
  refine ⟨h,fun i => (k i).trans ?_⟩
  unfold primaryWidths baseWidth
  linarith only [mul_pos hε (decayWeight_pos i.val)]

def ordinaryConditional (hε : 0 < (ε:ℝ)) (i : Fin d) :
    ConditionalLaw (parametersLaw d ε) (primaryWidths d ε i) 0 where
  draw p s := (p.1,replaceCoordinate i p.2 s)
  positive := primaryWidths_pos hε i
  preserving := by
    let := primaryLaw_probability d hε
    let := frozenDensity_probability (primaryWidths_pos hε i) 0
    let := frozenProduct_probability (primaryWidths_pos (d:=d) hε)
    have hm := resample_preserving (primaryWidths_pos hε) i
    have he := (MeasurePreserving.id penaltyLaw).prod hm
    exact he.comp (measurePreserving_prodAssoc penaltyLaw (primaryLaw d ε) _)

def centralConditional (d : ℕ) (hε : 0 < (ε:ℝ)) :
    ConditionalLaw (parametersLaw d ε) (1/2) (3/2) where
  draw p s := (s,p.2)
  positive := by norm_num
  preserving := by
    let := primaryLaw_probability d hε
    have hs : MeasurePreserving Prod.snd (parametersLaw d ε) (primaryLaw d ε) :=
      measurePreserving_snd
    let := parametersLaw_probability d hε
    exact Measure.measurePreserving_swap.comp (hs.prod (MeasurePreserving.id penaltyLaw))

end HighDimensionalNeumannPolya
