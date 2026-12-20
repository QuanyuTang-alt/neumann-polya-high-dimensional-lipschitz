module

public import HighDimensionalNeumannPolya.RowMajorant
public import HighDimensionalNeumannPolya.OperatorNormTriangles
public import HighDimensionalNeumannPolya.CountIntegration

/-! Bracketing a full perturbation by the two diagonal majorants.
All three comparisons are made on the very same probability space. -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace HighDimensionalNeumannPolya
variable {P H ρ : Type} [MeasurableSpace P] {μ : Measure P} [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [Fintype ρ]

def signedMajorant (S : Copies ρ H →L[ℂ] Copies ρ H) (q : Bool) (i : ρ) :=
  if q then rowMajorant S i else -rowMajorant S i

omit [FiniteDimensional ℂ H] in
theorem signedMajorant_self (S : Copies ρ H →L[ℂ] Copies ρ H) (q : Bool) (i : ρ) :
    IsSelfAdjoint (signedMajorant S q i) := by
  cases q
  · exact (rowMajorant_self S i).neg
  · exact rowMajorant_self S i

theorem signedMajorant_trace (S : Copies ρ H →L[ℂ] Copies ρ H) (q : Bool) (i : ρ) :
    traceNorm (signedMajorant S q i) ≤ ∑ j, traceNorm (rowEntry S j i) := by
  cases q
  · change traceNorm (-rowMajorant S i) ≤ _
    rw [traceNorm_neg (isTraceClass_of_finiteDimensional_domain _)]
    exact rowMajorant_trace _ _
  · exact rowMajorant_trace _ _

omit [FiniteDimensional ℂ H] in
theorem signedMajorant_kill {S : Copies ρ H →L[ℂ] Copies ρ H} {i : ρ} {x : H}
    (h : ∀ j, rowEntry S j i x = 0) (q : Bool) : signedMajorant S q i x = 0 := by
  cases q <;> simp [signedMajorant,rowMajorant_kill h]

def rowShift (A : ρ → P → H →L[ℂ] H) (S : Copies ρ H →L[ℂ] Copies ρ H)
    (q : Bool) (i : ρ) (p : P) := A i p - signedMajorant S q i

omit [MeasurableSpace P] [FiniteDimensional ℂ H] in
theorem rowShift_order {S : Copies ρ H →L[ℂ] Copies ρ H} (hs : IsSelfAdjoint S)
    (A : ρ → P → H →L[ℂ] H) (D : Copies ρ H →L[ℂ] Copies ρ H) (p : P) :
    rowFamily (rowShift A S true) p - D ≤ rowFamily A p - (D+S) ∧
    rowFamily A p - (D+S) ≤ rowFamily (rowShift A S false) p - D := by
  have hneg : finiteHilbertDiagonal (fun i => -rowMajorant S i) =
      -finiteHilbertDiagonal (rowMajorant S) := by ext x i; rfl
  simp only [rowFamily,rowShift,signedMajorant,Bool.false_eq_true,↓reduceIte,
    finiteHilbertDiagonal_sub,hneg]
  rw [add_comm D S,← sub_sub]
  exact ⟨sub_le_sub_right (sub_le_sub_left (rowMajorant_order hs).2 _) D,
    sub_le_sub_right (sub_le_sub_left (rowMajorant_order hs).1 _) D⟩

set_option maxHeartbeats 800000 in
theorem row_bracket {S D : Copies ρ H →L[ℂ] Copies ρ H} (hs : IsSelfAdjoint S)
    (hd : IsSelfAdjoint D) {A : ρ → P → H →L[ℂ] H} (hm : ∀ i, Measurable (A i))
    (ha : ∀ i p, IsSelfAdjoint (A i p)) (q : Bool) {v e : ℝ}
    (h : ∀ r, |(∫ p, negRealCount q (rowFamily (rowShift A S r) p-D) ∂μ) - v| ≤ e) :
    |(∫ p, negRealCount q (rowFamily A p - (D+S)) ∂μ) - v| ≤ e := by
  have hds : IsSelfAdjoint (D+S) := by
    change (D+S).adjoint = D+S
    rw [map_add,hd.adjoint_eq,hs.adjoint_eq]
  have hi := coupledCount_integrable (μ:=μ) (D:=D+S) q hm ha hds
  have hj (r : Bool) := coupledCount_integrable (μ:=μ) q (A:=rowShift A S r)
    (fun i => (hm i).sub measurable_const)
    (fun i p => (ha i p).sub (signedMajorant_self S r i)) hd
  have hx (p : P) : IsSelfAdjoint (rowFamily A p - (D+S)) := by
    change (rowFamily A p - (D+S)).adjoint = _
    rw [map_sub,hds.adjoint_eq,rowFamily,
      (finiteHilbertDiagonal_selfAdjoint (fun i => A i p) (fun i => ha i p)).adjoint_eq]
  have hy (r : Bool) (p : P) : IsSelfAdjoint (rowFamily (rowShift A S r) p - D) := by
    change (rowFamily (rowShift A S r) p - D).adjoint = _
    rw [map_sub,hd.adjoint_eq,rowFamily,
      (finiteHilbertDiagonal_selfAdjoint (fun i => rowShift A S r i p) (fun i =>
        (ha i p).sub (signedMajorant_self S r i))).adjoint_eq]
  apply abs_le.mpr
  constructor
  · apply (abs_le.mp (h false)).1.trans
    apply sub_le_sub_right
    exact integral_mono (hj false) hi fun p =>
      Nat.cast_le.mpr (finiteCount_inclusion_antitone q (hx p) (hy false p)
        (rowShift_order hs A D p).2)
  · apply le_trans _ (abs_le.mp (h true)).2
    apply sub_le_sub_right
    exact integral_mono hi (hj true) fun p =>
      Nat.cast_le.mpr (finiteCount_inclusion_antitone q (hy true p) (hx p)
        (rowShift_order hs A D p).1)

end HighDimensionalNeumannPolya
