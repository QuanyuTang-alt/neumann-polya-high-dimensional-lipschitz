module

public import HighDimensionalNeumannPolya.PhysicalRow

/-! The common sign on an ordinary angular output or auxiliary input. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : ℝ≥0} {t eig t₀ : ℝ}

set_option maxHeartbeats 650000 in
theorem PhysicalRow.ordinary (D : PhysicalRow d ι H)
    (he : 0 < (ε:ℝ)) (he' : (ε:ℝ) ≤ 1/1000) (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (hg : 1/2 ≤ eig) (k : Fin d) {σ : ℝ} (hs : |σ| = 1)
    (hy : ∀ i, 1/16 ≤ σ * D.y i k) :
    ConditionalRow (D.matrix ε t eig) (ordinaryConditional he k) (t₀*(1/32)) (rowHeight t₀) σ := by
  refine ⟨(D.continuous_matrix _ _ _).measurable,D.self_matrix _ _ _,?_⟩
  filter_upwards [parametersLaw_box d he] with p hp
  let v := EuclideanSpace.basisFun (Fin d) ℝ k
  let r := replaceCoordinate k p.2 0
  have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one k
  have hr (s : ℝ) : r + s • v = replaceCoordinate k p.2 s := by
    unfold r replaceCoordinate v
    rw [add_assoc,← add_smul]
    congr 2
    ring
  refine ⟨⟨finitePhysicalDirectionalOperator D.b ε t eig (D.offset eig p.1) r D.y v D.W,
    primaryWidths_pos he k,by positivity,rowHeight_pos ht₀,min_le_left _ _,hs,
    analyticAt_finitePhysicalDirectionalOperator _ _ _ _ _ _ _ _ _,?_,fun _ => D.self_matrix _ _ _ _,?_⟩⟩
  · intro s
    unfold finitePhysicalDirectionalOperator matrix physicalMatrixFamily
    simp only [physicalDirectionalMultiplier_real ε t eig _ r _ v hv s,hr,ordinaryConditional]
  · intro u hu s hx w
    have hD (i : ι) : t₀ ≤ physicalFrozenD ε t (r+s • v) (D.y i) := by
      rw [hr]
      exact ht.trans (physicalFrozenD_ge _ _ _ _ (primary_replace_box hp k hx))
    have hB (i : ι) : 1/32 ≤ σ * ⟪v,D.y i + (r+s • v)⟫_ℝ := by
      rw [hr]
      exact primary_replace_sign hp he' k hs hx (hy i)
    have h := finitePhysicalDirectionalOperator_signed_lower D.b ε t eig (D.offset eig p.1)
      r D.y v hv D.W D.self s u σ (1/2) t₀ (1/32) (by norm_num) hg ht₀.le hD hu.1.le
      ((pow_le_pow_left₀ hu.1.le hu.2 2).trans (rowHeight_sq ht₀)) (by norm_num) hB w
    norm_num at h
    exact h

end HighDimensionalNeumannPolya
