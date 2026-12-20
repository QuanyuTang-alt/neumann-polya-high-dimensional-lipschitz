module

public import HighDimensionalNeumannPolya.AngularRealFamily

/-! Integrability of every angular count, without any restrictions
on the frozen parameters beyond their common admissible range. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {ε : ℝ≥0} {t l : ℝ} {A : Set (Point d)}
  {R : ℕ → Quadrature A}
variable {a x σ : ℝ} {r : Point d} {j : Fin d}
namespace AngularCountRow
variable (D : AngularCountRow d) (C : GridSource d) (ha : 0 < a) (ht : 0 < t)
  (p : OrdinaryFrozenParameters d ε)

theorem approximate {M : GridSequence R} {T : FreeL2 d →L[ℂ] FreeL2 d}
    (hf : Fine R) (h : RowApproximation R M T) :
    ∃ N : GridSequence R, RowApproximation R N (D.op T) := by
  have hb : GridSymbol R (fun n => D.b ∘ (R n).raw.y) D.weight :=
    ⟨hf,D.weight_continuous.continuousOn,fun _ _ => rfl⟩
  have hg (i : D.s) : GridSymbol R (fun n => D.g i.val ∘ (R n).raw.y) (D.column i.val) :=
    ⟨hf,(D.column_continuous _).continuousOn,fun _ _ => rfl⟩
  have hs := RowApproximation.sum (fun i : D.s => h.sandwich (hg i) (D.column_self i.val))
  have he : D.core T = ∑ i : D.s, (D.column i.val).operator volume * T *
      (D.column i.val).operator volume := by
    exact (Finset.sum_attach D.s (fun i => (D.column i).operator volume * T *
      (D.column i).operator volume)).symm
  rw [op,he]
  exact ⟨_,hs.sandwich hb D.weight_self⟩

theorem count_integrable (hd : 1 ≤ (d:ℝ)/2) (hε : 0 < (ε:ℝ)) (hl : 0 < l) :
    Integrable (rowCount ht (D.op (trial C ε ha ht).operator) l) (admissibleLaw d ε) := by
  let R := Quadrature.sequence (trialBand_compact (d:=d) ε t)
  have hf : Fine R := Quadrature.radius_sequence _
  obtain ⟨M,h⟩ := D.approximate hf (hf.approximation C ha ht)
  exact (h.average hd hε ht hl (fun _ => le_rfl) (h.limit.err hf ε t)).1

theorem ordinary_value (hσ : |σ| = 1) (he : p.coords = (l,realCoordinateShift r j σ x))
    (a t : ℝ) (ξ : Point d) :
    D.value p a t ξ = ordinaryScalarBoundaryValue ε a t l r j σ D.b x ξ := by
  have h := p.ordinary hσ he t ξ
  rw [ordinaryFrozenDenominatorPolynomial,ordinaryDenominatorPolynomial_real] at h
  rw [p.classical,ordinaryScalarBoundaryValue,Complex.ofReal_injective h]

theorem central_value (he : p.coords = (x,r)) (a t : ℝ) (ξ : Point d) :
    D.value p a t ξ = centralScalarBoundaryValue ε a t r D.b x ξ := by
  have h := p.central he t ξ
  rw [centralFrozenDenominatorPolynomial,centralDenominatorPolynomial_real] at h
  rw [p.classical,centralScalarBoundaryValue,Complex.ofReal_injective h]

end AngularCountRow
end HighDimensionalNeumannPolya
