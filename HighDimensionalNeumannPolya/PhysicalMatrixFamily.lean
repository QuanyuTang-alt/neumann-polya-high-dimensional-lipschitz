module

public import HighDimensionalNeumannPolya.FinitePhysicalSignedLine
public import HighDimensionalNeumannPolya.LocalSignedStrip
public import HighDimensionalNeumannPolya.GaussianMoments

/-! A frozen numerator along arbitrary isometric parameter slices.
This covers both an entire active row and a free diagonal cell. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann

variable {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {d n : ℕ}

theorem physicalFrozenD_ge (ε : ℝ≥0) (t : ℝ) (r y : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    t ≤ physicalFrozenD ε t r y := by
  have h := frozenDSymbol_ge ε t r (momentumToFrequency y) hr
  rwa [← physicalFrozenD_physicalMomentum, physicalMomentum_momentumToFrequency] at h

def physicalMatrixFamily (b : OrthonormalBasis ι ℂ H)
    (ε : ℝ≥0) (t eig : ℝ) (p : ι → ℝ) (y : ι → Point d)
    (A : H →L[ℂ] H) (r : Point d) : H →L[ℂ] H :=
  finiteBasisDiagonal b (fun i => (eig * physicalFrozenD ε t r (y i) ^ 2 + p i : ℝ)) - A

omit [CompleteSpace H] in
theorem continuous_physicalMatrixFamily (b : OrthonormalBasis ι ℂ H)
    (ε : ℝ≥0) (t eig : ℝ) (p : ι → ℝ) (y : ι → Point d)
    (A : H →L[ℂ] H) :
    Continuous (physicalMatrixFamily b ε t eig p y A) := by
  unfold physicalMatrixFamily finiteBasisDiagonal physicalFrozenD
  fun_prop

theorem physicalMatrixFamily_selfAdjoint (b : OrthonormalBasis ι ℂ H)
    (ε : ℝ≥0) (t eig : ℝ) (p : ι → ℝ) (y : ι → Point d)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (r : Point d) :
    IsSelfAdjoint (physicalMatrixFamily b ε t eig p y A r) :=
  (finiteBasisDiagonal_selfAdjoint b _).sub hA

theorem physicalMatrixFamily_strip (b : OrthonormalBasis ι ℂ H)
    (ε : ℝ≥0) {t eig : ℝ} (p : ι → ℝ) (y : ι → Point d)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (r : Point d)
    (ζ : ParameterSpace (n+1) →ₗᵢ[ℝ] Point d)
    {v : ParameterSpace (n+1)} (hv : ‖v‖ = 1) {Q : Set (ParameterSpace (n+1))}
    {σ g h : ℝ} (heig : 1/2 ≤ eig) (ht : 0 < t) (hg : 0 ≤ g)
    (hh : h^2 ≤ t/2)
    (hr : ∀ x ∈ Q, ∀ i : Fin d, |(r + ζ x) i| ≤ ε * decayWeight i.val)
    (hy : ∀ x ∈ Q, ∀ i, g ≤ σ * ⟪ζ v, y i + (r + ζ x)⟫_ℝ) :
    SignedStripOn (fun x => physicalMatrixFamily b ε t eig p y A (r + ζ x))
      v Q σ (t * g) h := by
  intro x
  have hv' : ‖ζ v‖ = 1 := (ζ.norm_map _).trans hv
  have he (s : ℝ) : r + ζ (x + s • v) = (r + ζ x) + s • ζ v := by
    rw [map_add, map_smul, add_assoc]
  refine ⟨finitePhysicalDirectionalOperator b ε t eig p (r + ζ x) y (ζ v) A,
    analyticAt_finitePhysicalDirectionalOperator _ _ _ _ _ _ _ _ _, ?_, ?_⟩
  · intro s
    unfold finitePhysicalDirectionalOperator physicalMatrixFamily
    simp only [physicalDirectionalMultiplier_real ε t eig _ (r+ζ x) _ (ζ v) hv' s, he]
  · intro u hu s hs w
    have hD (i : ι) : t ≤ physicalFrozenD ε t ((r + ζ x) + s • ζ v) (y i) := by
      rw [← he]
      exact physicalFrozenD_ge _ _ _ _ (hr _ hs)
    have hlow (i : ι) : g ≤ σ * ⟪ζ v, y i + ((r + ζ x) + s • ζ v)⟫_ℝ := by
      rw [← he]
      exact hy _ hs i
    have hsign := finitePhysicalDirectionalOperator_signed_lower b ε t eig p (r+ζ x) y (ζ v)
      hv' A hA s u σ (1/2) t g (by norm_num) heig ht.le hD hu.1.le
      ((pow_le_pow_left₀ hu.1.le hu.2 2).trans hh) hg hlow w
    norm_num at hsign
    exact hsign

end HighDimensionalNeumannPolya
