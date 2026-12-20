module

public import HighDimensionalNeumannPolya.GridPrecision

/-! Weighted Cauchy--Schwarz with the same gap as for the directional
variation. This avoids any supremum over the frame parameter. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
namespace GridPrecision
variable {P : GridPrecision} {C : GridSource d} {w g z : ℝ} {U : OrthogonalFrame d}

private theorem product_bound {x y u v A B : ℝ} (hg : 0 < g)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : x^2 ≤ u^2*A) (hy : y^2 ≤ v^2*B) :
    x*y ≤ u*v*(g*B + g⁻¹*A) := by
  have hl : A*B ≤ (g*B+g⁻¹*A)^2 := by
    have he : g*B*(g⁻¹*A) = A*B := by field_simp
    nlinarith only [he,sq_nonneg (g*B),sq_nonneg (g⁻¹*A),mul_nonneg hA hB]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow (u*v),mul_pow]
  exact (mul_le_mul hx hy (sq_nonneg _) (by positivity)).trans
    ((mul_mul_mul_comm _ _ _ _).le.trans (mul_le_mul_of_nonneg_left hl (by positivity)))

theorem hs_product (s : GridSmallScale d g z) (hw : 0 ≤ w) (k : Fin d) (i j : SignedSlot d)
    {x y : ℝ}
    (hx : x^2 ≤ (slotDecay P.b i)^2*(P.K*w*C.line P.a k U))
    (hy : y^2 ≤ (slotDecay P.b j)^2*(P.K*w*C.S)) :
    x*y ≤ P.K*w*P.score C g z U k*(slotDecay P.b i*slotDecay P.b j) := by
  have := C.line_nonneg P.a k U
  have := C.S_nonneg
  have := P.positive
  refine (product_bound s.pos (slotDecay_pos _ _).le (slotDecay_pos _ _).le
    (by positivity) (by positivity) hx hy).trans ?_
  have ht := mul_le_mul_of_nonneg_right s.gap (show 0 ≤ P.K*w*C.S by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add ht (le_refl _)) (mul_nonneg
    (slotDecay_pos P.b i).le (slotDecay_pos P.b j).le)).trans_eq ?_
  unfold score
  ring

theorem price_bound (s : GridSmallScale d g z) (hw : 0 ≤ w) (U : OrthogonalFrame d)
    (i j : SignedSlot d) (p : PrimaryRotationFactor d)
    {x y : ℝ}
    (hx : x ≤ P.K*w*P.score C g z U p.1.1*(slotDecay P.b i*slotDecay P.b j))
    (hy : y ≤ P.K*w*P.score C g z U p.1.1*(slotDecay P.b j*slotDecay P.b i)) :
    (C.rotate U).small g (P.size w i*P.size w j) p.1.1 + x + y +
      GridBand.farPrice d ((d:ℝ)^300) (Real.sqrt (P.remainder C w g U)) ≤
        P.charge C w g z U i j p := by
  have h := (C.rotate U).small_le p.1.1 s (C.axis_le_line P.rate P.half p.1.1 U)
    (mul_nonneg (P.size_nonneg w i) (P.size_nonneg w j))
  rw [C.rotate_S] at h
  refine (add_le_add (add_le_add (add_le_add h hx) hy) le_rfl).trans_eq ?_
  rw [P.size_mul w hw,charge,unitPrice,score,GridBand.farPrice]
  have he := Real.sq_sqrt (P.remainder_nonneg C w g hw U)
  change GridSource.smallFactor C.L * _ * _ + _ + _ + _ = _
  conv_rhs => rw [← he]
  ring

end GridPrecision
end HighDimensionalNeumannPolya
