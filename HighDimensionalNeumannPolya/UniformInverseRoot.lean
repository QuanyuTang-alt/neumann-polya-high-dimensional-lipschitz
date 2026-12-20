module

public import HighDimensionalNeumannPolya.UniformPrincipalRoot

/-!
The inverse principal root in the Banach algebra of bounded continuous
functions, followed by the actual L² multiplier. Differentiability is
in supremum norm and operator norm, respectively.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped BoundedContinuousFunction

namespace HighDimensionalNeumannPolya

variable {α : Type*} [TopologicalSpace α]

def uniformInversePrincipalRoot (f : α →ᵇ ℂ) : α →ᵇ ℂ :=
  Ring.inverse (uniformPrincipalRoot f)

theorem uniformPrincipalRoot_inverse (f : α →ᵇ ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hreal : ∀ x, δ ^ 2 ≤ (f x).re) :
    IsUnit (uniformPrincipalRoot f) ∧
      ∀ x, uniformInversePrincipalRoot f x = (Complex.sqrt (f x))⁻¹ := by
  have hpos (x : α) : 0 < (f x).re := (sq_pos_of_pos hδ).trans_le (hreal x)
  have hne (x : α) : Complex.sqrt (f x) ≠ 0 :=
    principalRoot_ne_zero (Complex.slitPlane_ne_zero (Or.inl (hpos x)))
  let v : α →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => (Complex.sqrt (f x))⁻¹)
      ((positivePrincipalRoot f hpos).continuous.inv₀ hne)
      (δ⁻¹) (fun x => inversePrincipalRoot_norm_le hδ (hreal x))
  have hl : uniformPrincipalRoot f * v = 1 := by
    ext x
    change uniformPrincipalRoot f x * (Complex.sqrt (f x))⁻¹ = 1
    rw [uniformPrincipalRoot_apply f hpos, mul_inv_cancel₀ (hne x)]
  have hr : v * uniformPrincipalRoot f = 1 := by rw [mul_comm]; exact hl
  have hu : IsUnit (uniformPrincipalRoot f) := isUnit_iff_exists.mpr ⟨v, hl, hr⟩
  refine ⟨hu, ?_⟩
  have hi : uniformInversePrincipalRoot f = v := by
    apply hu.mul_left_inj.mp
    change Ring.inverse (uniformPrincipalRoot f) * uniformPrincipalRoot f =
      v * uniformPrincipalRoot f
    rw [Ring.inverse_mul_cancel _ hu, hr]
  intro x
  rw [hi]
  rfl

theorem differentiableAt_uniformInversePrincipalRoot_comp
    (f : ℂ → α →ᵇ ℂ) {z : ℂ} {δ : ℝ}
    (hf : DifferentiableAt ℂ f z) (hδ : 0 < δ)
    (hreal : ∀ x, δ ^ 2 ≤ (f z x).re) :
    DifferentiableAt ℂ (fun w => uniformInversePrincipalRoot (f w)) z :=
  (differentiableAt_inverse (𝕜 := ℂ)
    (uniformPrincipalRoot_inverse (f z) hδ hreal).1).comp z
      (differentiableAt_uniformPrincipalRoot_comp f hf hδ hreal)

variable [MeasurableSpace α] [BorelSpace α]

theorem differentiableAt_uniformInverseRoot_multiplier (μ : Measure α)
    (f : ℂ → α →ᵇ ℂ) {z : ℂ} {δ : ℝ}
    (hf : DifferentiableAt ℂ f z) (hδ : 0 < δ)
    (hreal : ∀ x, δ ^ 2 ≤ (f z x).re) :
    DifferentiableAt ℂ (fun w =>
      continuousMultiplier μ (uniformInversePrincipalRoot (f w))) z :=
  (continuousMultiplier μ).differentiableAt.comp z
    (differentiableAt_uniformInversePrincipalRoot_comp f hf hδ hreal)

end HighDimensionalNeumannPolya
