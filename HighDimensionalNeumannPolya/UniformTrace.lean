module

public import HighDimensionalNeumannPolya.FiniteHilbertColumns
public import HighDimensionalNeumannPolya.TraceSpace

/-! Parameter-dependent finite sums with fixed trace-class coefficients.
Keeping these coefficients independent of the random translations
allows the same polar columns to be used throughout the average. -/

@[expose] public noncomputable section
open Set
namespace HighDimensionalNeumannPolya
variable {P H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {s : Set P} {E F : P → H →L[ℂ] H} {u v : ℝ}

def UniformTrace (s : Set P) (E : P → H →L[ℂ] H) (u : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Z : ι → H →L[ℂ] H) (c : ι → P → ℂ),
    (∑ i, traceNorm (Z i)) ≤ u ∧ (∀ i, ∀ p ∈ s, ‖c i p‖ ≤ 1) ∧
      ∀ p ∈ s, E p = ∑ i, c i p • Z i

namespace UniformTrace

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem const (s : Set P) (A : H →L[ℂ] H) :
    UniformTrace s (fun _ => A) (traceNorm A) :=
  ⟨Unit,inferInstance,fun _ => A,fun _ _ => 1,by simp,by simp,by simp⟩

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem congr (h : UniformTrace s E u) (he : ∀ p ∈ s, E p = F p) :
    UniformTrace s F u := by
  obtain ⟨ι,hi,Z,c,hu,hc,hE⟩ := h
  exact ⟨ι,hi,Z,c,hu,hc,fun x hx => (he x hx).symm.trans (hE x hx)⟩

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem mono (h : UniformTrace s E u) (hu : u ≤ v) : UniformTrace s E v := by
  obtain ⟨ι,hi,Z,c,hz,hc,hE⟩ := h
  exact ⟨ι,hi,Z,c,hz.trans hu,hc,hE⟩

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem add (h : UniformTrace s E u) (k : UniformTrace s F v) :
    UniformTrace s (fun x => E x + F x) (u+v) := by
  obtain ⟨ι,hi,Z,c,hz,hc,hE⟩ := h
  obtain ⟨κ,hk,Y,b,hy,hb,hF⟩ := k
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim Z Y,Sum.elim c b,?_,?_,?_⟩
  · rw [Fintype.sum_sum_type]
    exact add_le_add hz hy
  · rintro (i|j)
    · exact hc i
    · exact hb j
  · intro x hx
    dsimp only
    rw [Fintype.sum_sum_type,hE x hx,hF x hx]
    rfl

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem neg (h : UniformTrace s E u) : UniformTrace s (fun x => -E x) u := by
  obtain ⟨ι,hi,Z,c,hz,hc,hE⟩ := h
  refine ⟨ι,hi,Z,fun i x => -c i x,hz,?_,?_⟩
  · simpa only [norm_neg] using hc
  · intro x hx
    simp only [neg_smul,Finset.sum_neg_distrib,hE x hx]

theorem mul_left (h : UniformTrace s E u) (A : H →L[ℂ] H) :
    UniformTrace s (fun x => A * E x) (‖A‖*u) := by
  obtain ⟨ι,hi,Z,c,hz,hc,hE⟩ := h
  refine ⟨ι,hi,fun i => A * Z i,c,?_,hc,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left hz (norm_nonneg A))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      traceNorm_comp_left_le (isTraceClass_of_finiteDimensional_domain (Z i)) _
  · intro x hx
    simp only [hE x hx,Finset.mul_sum,mul_smul_comm]

theorem mul_right (h : UniformTrace s E u) (A : H →L[ℂ] H) :
    UniformTrace s (fun x => E x * A) (‖A‖*u) := by
  obtain ⟨ι,hi,Z,c,hz,hc,hE⟩ := h
  refine ⟨ι,hi,fun i => Z i * A,c,?_,hc,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left hz (norm_nonneg A))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      traceNorm_comp_right_le (isTraceClass_of_finiteDimensional_domain (Z i)) _
  · intro x hx
    simp only [hE x hx,Finset.sum_mul,smul_mul_assoc]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem split_bool (h : UniformTrace s E u) (k : UniformTrace s F v) :
    UniformTrace (Set.univ ×ˢ s) (fun p : Bool × P => if p.1 then E p.2 else F p.2)
      (u+v) := by
  obtain ⟨ι,hi,Z,c,hz,hc,hE⟩ := h
  obtain ⟨κ,hk,Y,b,hy,hb,hF⟩ := k
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim Z Y,
    Sum.elim (fun i p => if p.1 then c i p.2 else 0)
      (fun j p => if p.1 then 0 else b j p.2),?_,?_,?_⟩
  · rw [Fintype.sum_sum_type]
    exact add_le_add hz hy
  · rintro (i|j) ⟨a,x⟩ hx
    · cases a <;> simp [hc i x hx.2]
    · cases a <;> simp [hb j x hx.2]
  · rintro ⟨a,x⟩ hx
    cases a <;> simp [Fintype.sum_sum_type,hE x hx.2,hF x hx.2]

end UniformTrace
end HighDimensionalNeumannPolya
