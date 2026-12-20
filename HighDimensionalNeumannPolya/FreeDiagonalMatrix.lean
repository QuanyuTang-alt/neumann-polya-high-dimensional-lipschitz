module

public import HighDimensionalNeumannPolya.PrimaryPairAverage

/-! Identifying the free packets with diagonal inverse compressions in
an arbitrary orthonormal basis. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ε : ℝ≥0} {t eig : ℝ} {ι H K : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

structure FreeDiagonal (d : ℕ) (ι H : Type) [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  b : OrthonormalBasis ι ℂ H
  p : ι → ℝ
  y : ι → Point d

theorem primarySymbol_ae_ne [Nontrivial (Point d)] (hε : 0 < (ε:ℝ)) (hε' : (ε:ℝ) ≤ 1)
    (ht : 0 < t) (heig : 1/2 ≤ eig) (p : ℝ) (y : Point d) :
    ∀ᵐ r ∂primaryLaw d ε, primarySymbol ε t eig p y r ≠ 0 := by
  let s : ParameterSlice d d :=
    { ε := ε, t := t, eig := eig, δ := sliceWidth d ε, r := 0
      ζ := LinearIsometry.id, ht := ht, heig := heig
      hδ := sliceWidth_pos d hε, hδ' := sliceWidth_le d hε'
      box := by
        intro x hx i
        simp only [LinearIsometry.id_apply, zero_add]
        have hi := (hx i).le.trans (sliceWidth_small ε i)
        unfold primaryWidths baseWidth at hi
        linarith only [hi, mul_pos hε (decayWeight_pos i.val)] }
  have h : ∀ᵐ r ∂primaryLaw d ε, s.freeSymbol p y r ≠ 0 := (s.freeSymbol_ae_ne p y).filter_mono
    (withDensity_absolutelyContinuous volume _).ae_le
  simpa only [ParameterSlice.freeSymbol, ParameterSlice.shift, s,
    LinearIsometry.id_apply, zero_add, primarySymbol] using h

namespace FreeDiagonal
variable (D : FreeDiagonal d ι H)

def matrix (ε : ℝ≥0) (t eig : ℝ) (r : Point d) :=
  finiteBasisDiagonal D.b fun i => primarySymbol ε t eig (D.p i) (D.y i) r

omit [CompleteSpace H] in
theorem continuous_matrix (ε : ℝ≥0) (t eig : ℝ) : Continuous (D.matrix ε t eig) := by
  unfold matrix finiteBasisDiagonal primarySymbol physicalFrozenD
  fun_prop

theorem self_matrix (ε : ℝ≥0) (t eig : ℝ) (r : Point d) :
    IsSelfAdjoint (D.matrix ε t eig r) := finiteBasisDiagonal_selfAdjoint D.b _

def packet (C : K →L[ℂ] H) : FreePacket d ι K :=
  ⟨D.p,D.y,fun i => C.adjoint (D.b i)⟩

theorem packet_mass (C : K →L[ℂ] H) :
    (D.packet C).mass Finset.univ = hilbertSchmidtNorm C ^ 2 := by
  rw [← hilbertSchmidtNorm_adjoint, finiteHS_sq_sum _ D.b]
  rfl

omit [CompleteSpace H] in
theorem regular [Nontrivial (Point d)] (hε : 0 < (ε:ℝ)) (hε' : (ε:ℝ) ≤ 1)
    (ht : 0 < t) (heig : 1/2 ≤ eig) :
    ∀ᵐ r ∂primaryLaw d ε, ∀ i, primarySymbol ε t eig (D.p i) (D.y i) r ≠ 0 :=
  ae_all_iff.mpr fun _ => primarySymbol_ae_ne hε hε' ht heig _ _

omit [CompleteSpace H] in
theorem unit_matrix {r : Point d} (h : ∀ i, primarySymbol ε t eig (D.p i) (D.y i) r ≠ 0) :
    IsUnit (D.matrix ε t eig r) := by
  have h' := finiteBasisDiagonal_mul_inverse D.b _ (fun i => inv_ne_zero (h i))
  simp only [inv_inv] at h'
  exact ⟨⟨_,_,finiteBasisDiagonal_mul_inverse _ _ h,h'⟩,rfl⟩

theorem packet_eq (C : K →L[ℂ] H) {r : Point d}
    (h : ∀ i, primarySymbol ε t eig (D.p i) (D.y i) r ≠ 0) :
    compressedResolvent (D.matrix ε t eig r) C =
      (D.packet C).freeAt ε t eig Finset.univ r := by
  rw [compressedResolvent, matrix, finiteBasisDiagonal_inverse _ _ h]
  ext x
  simp only [finiteBasisDiagonal, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
    InnerProductSpace.rankOne_apply, map_sum, map_smul, ContinuousLinearMap.adjoint_inner_left,
    FreePacket.freeAt, packet]

end FreeDiagonal
end HighDimensionalNeumannPolya
