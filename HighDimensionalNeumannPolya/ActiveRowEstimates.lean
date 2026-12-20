module

public import HighDimensionalNeumannPolya.ActivePhysicalRow
public import HighDimensionalNeumannPolya.WeakExtension

/-! Unit, compression and threshold perturbation estimates on the
entire grid. The losses use the row's own index. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped NNReal
namespace HighDimensionalNeumannPolya
namespace PhysicalRow

variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {ε : ℝ≥0} {t t₀ eig : ℝ} {D : PhysicalRow d ι H} {q : RowDirection d}

def weakCost (q : RowDirection d) (ε : ℝ≥0) (t₀ : ℝ) :=
  singleStripConstant * RowDirection.cost q ε t₀ + ((1/2)*t₀^2)⁻¹

theorem Supported.estimates (hs : D.Supported q)
    (he : 0 < (ε:ℝ)) (he' : (ε:ℝ) ≤ 1/1000) (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (hg : 1/2 ≤ eig) :
    (∀ᵐ p ∂parametersLaw d ε, IsUnit (D.matrix ε t eig p)) ∧
    WeakCompression (parametersLaw d ε) (D.matrix ε t eig) (weakCost q ε t₀) := by
  let := parametersLaw_probability d he
  obtain ⟨δ,b,κ,h,σ,s,r,hr⟩ := RowDirection.conditional q (D.filled q) he he' ht₀ ht hg
    (D.filled_active q)
  have hw := r.weak
  rw [hr] at hw
  constructor
  · filter_upwards [parametersLaw_box d he,r.unit] with p hp hu
    exact (D.fill_change q hs ht₀ ht hg hp).unit hu
  · apply hw.extend (mul_nonneg singleStripConstant_pos.le (RowDirection.cost_nonneg q ε ht₀))
      (D.continuous_matrix _ _ _).measurable (D.self_matrix _ _ _)
      (L:=(1 : H →L[ℂ] H)) ContinuousLinearMap.norm_id_le
    filter_upwards [parametersLaw_box d he,r.unit] with p hp hu
    have hi := (D.fill_change q hs ht₀ ht hg hp).inverse hu
    rw [norm_sub_rev] at hi
    rw [ContinuousLinearMap.adjoint_one]
    change ‖Ring.inverse (D.matrix ε t eig p) - 1 * (Ring.inverse ((D.filled q).matrix ε t eig p) * 1)‖ ≤ _
    rw [one_mul,mul_one]
    exact hi

theorem Supported.count (hs : D.Supported q)
    (he : 0 < (ε:ℝ)) (he' : (ε:ℝ) ≤ 1/1000) (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (hg : 1/2 ≤ eig) {Y : H →L[ℂ] H} (hy : IsSelfAdjoint Y)
    (hz : ∀ i, ¬ D.enabled q i → Y (D.b i) = 0) (j k : Bool) :
    (∫ p, |(finiteMatrixNegativeCountWithInclusion j (D.matrix ε t eig p-Y) : ℝ) -
      finiteMatrixNegativeCountWithInclusion k (D.matrix ε t eig p)| ∂parametersLaw d ε) ≤
        rowCountConstant * RowDirection.cost q ε t₀ * traceNorm Y := by
  let := parametersLaw_probability d he
  obtain ⟨δ,b,κ,h,σ,s,r,hr⟩ := RowDirection.conditional q (D.filled q) he he' ht₀ ht hg
    (D.filled_active q)
  have hh := r.count hy j k
  rw [hr] at hh
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hh
  filter_upwards [parametersLaw_box d he] with p hp
  let D' : PhysicalRow d ι H := {D with W := D.W+Y, self := D.self.add hy}
  have hs' : D'.Supported q := by
    refine ⟨hs.nonneg,?_⟩
    intro i hi
    obtain ⟨h1,h2⟩ := hs.vanishes i hi
    refine ⟨?_,h2⟩
    change (D.W+Y) (D.b i) = 0
    rw [add_apply,h1,hz i hi,add_zero]
  have hc : finiteMatrixNegativeCountWithInclusion j ((D.filled q).matrix ε t eig p-Y) =
      finiteMatrixNegativeCountWithInclusion j (D.matrix ε t eig p-Y) := by
    rw [matrix_eq,matrix_eq,sub_sub,sub_sub]
    exact (D'.fill_change q hs' ht₀ ht hg hp).count j
  have hk : finiteMatrixNegativeCountWithInclusion k ((D.filled q).matrix ε t eig p) =
      finiteMatrixNegativeCountWithInclusion k (D.matrix ε t eig p) :=
    (D.fill_change q hs ht₀ ht hg hp).count k
  rw [hc,hk]

end PhysicalRow
end HighDimensionalNeumannPolya
