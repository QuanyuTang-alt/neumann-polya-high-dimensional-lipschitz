module

public import HighDimensionalNeumannPolya.WeakSobolevRestriction
public import HighDimensionalNeumannPolya.StrictFormIndex

/-!
The manuscript's actual full-space cutoff form and its strict positive
index on `H¹(ℝᵈ)`. Multiplication after restriction is defined for every
weak Sobolev input. The image argument proves `N_f ≤ N_N(p)` without
assuming finite Neumann count, boundary regularity or compact resolvent.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

def wholeSpaceCutoffTrialLinear (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) : Sobolev (⊤ : Opens (Point d)) →ₗ[ℂ] Sobolev Ω :=
  (spatialCutoffSobolevLinear hf hL).comp (sobolevRestrictionLinear le_top)

def wholeSpaceCutoffForm (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (p : ℝ) (u : Sobolev (⊤ : Opens (Point d))) : ℝ :=
  positiveForm p (wholeSpaceCutoffTrialLinear hf hL u)

def wholeSpaceCutoffIndex (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (p : ℝ) : ℕ∞ :=
  strictFormIndex (wholeSpaceCutoffForm hf hL p)

theorem wholeSpaceCutoffTrialLinear_value (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (u : Sobolev (⊤ : Opens (Point d))) :
    value Ω (wholeSpaceCutoffTrialLinear hf hL u) =
      (spatialCutoffValueSymbol hf).operator (volume.restrict (Ω : Set (Point d)))
        (openRestrictionLinear le_top (value ⊤ u)) := rfl

theorem wholeSpaceCutoffTrialLinear_gradient (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (u : Sobolev (⊤ : Opens (Point d))) (i : Fin d) :
    gradient Ω (wholeSpaceCutoffTrialLinear hf hL u) i =
      (spatialCutoffValueSymbol hf).operator (volume.restrict (Ω : Set (Point d)))
        (openRestrictionLinear le_top (gradient ⊤ u i)) +
      (spatialCutoffDerivativeSymbol hf hL i).operator
        (volume.restrict (Ω : Set (Point d))) (openRestrictionLinear le_top (value ⊤ u)) := rfl

theorem wholeSpaceCutoffForm_zero (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (p : ℝ) : wholeSpaceCutoffForm hf hL p 0 = 0 := by
  simp only [wholeSpaceCutoffForm, map_zero, positiveForm, mass, energy,
    inner_zero_left, Complex.zero_re, mul_zero, sub_zero]

theorem wholeSpaceCutoffIndex_le_formIndex (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (p : ℝ) :
    wholeSpaceCutoffIndex hf hL p ≤ formIndex Ω p := by
  change strictFormIndex (wholeSpaceCutoffForm hf hL p) ≤ strictFormIndex (positiveForm p)
  apply strictFormIndex_le_of_pullback _ _ (wholeSpaceCutoffTrialLinear hf hL)
  · simp only [positiveForm, mass, energy, map_zero,
      inner_zero_left, Complex.zero_re, mul_zero, sub_zero]
  · intro u hu
    exact hu

theorem wholeSpaceCutoffIndex_le_count (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) {p : ℝ} (hp : 0 < p) :
    wholeSpaceCutoffIndex hf hL p ≤ count Ω p := by
  rw [count_eq_formIndex Ω hp]
  exact wholeSpaceCutoffIndex_le_formIndex hf hL p

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem operatorIndex_le_wholeSpaceCutoffIndex_of_domination
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L) (p : ℝ)
    (A : H →L[ℂ] H) (J : H →ₗ[ℂ] Sobolev (⊤ : Opens (Point d)))
    (hdom : ∀ u, (⟪u, A u⟫_ℂ).re ≤ 2 * wholeSpaceCutoffForm hf hL p (J u)) :
    operatorPositiveIndex A ≤ wholeSpaceCutoffIndex hf hL p := by
  change strictFormIndex (fun u => (⟪u, A u⟫_ℂ).re) ≤
    strictFormIndex (wholeSpaceCutoffForm hf hL p)
  apply strictFormIndex_le_of_pullback _ _ J (wholeSpaceCutoffForm_zero hf hL p)
  intro u hu
  have h := hu.trans_le (hdom u)
  linarith only [h]

end HighDimensionalNeumannPolya
