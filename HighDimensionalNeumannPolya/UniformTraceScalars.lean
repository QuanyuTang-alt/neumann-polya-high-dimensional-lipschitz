module

public import HighDimensionalNeumannPolya.UniformTrace

/-! Closure of simultaneous trace expansions under scalar
multiplication and summation. -/

@[expose] public noncomputable section
open Set
namespace HighDimensionalNeumannPolya
namespace UniformTrace
variable {P H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {s : Set P} {E F : P → H →L[ℂ] H} {u v : ℝ}

theorem smul {c : P → ℂ} (h : UniformTrace s E u) (hc : ∀ p ∈ s, ‖c p‖ ≤ 1) :
    UniformTrace s (fun x => c x • E x) u := by
  obtain ⟨ι,hi,Z,b,hz,hb,he⟩ := h
  refine ⟨ι,hi,Z,fun i x => c x * b i x,hz,?_,?_⟩
  · intro i x hx
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hb i x hx)).trans (hc x hx)
  · intro x hx
    simp only [he x hx,Finset.smul_sum,smul_smul]

theorem sum {ι : Type} (t : Finset ι) (E : ι → P → H →L[ℂ] H) {v : ι → ℝ}
    (h : ∀ i ∈ t, UniformTrace s (E i) (v i)) :
    UniformTrace s (fun x => ∑ i ∈ t, E i x) (∑ i ∈ t, v i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [traceNorm_zero] using const s (0 : H →L[ℂ] H)
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

theorem nonneg (h : UniformTrace s E u) : 0 ≤ u := by
  obtain ⟨ι,hi,Z,_,hz,_⟩ := h
  exact (Finset.sum_nonneg (fun i _ => show 0 ≤ traceNorm (Z i) from ENNReal.toReal_nonneg)).trans hz

theorem sub (h : UniformTrace s E u) (k : UniformTrace s F v) :
    UniformTrace s (fun x => E x - F x) (u+v) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem zero (s : Set P) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    UniformTrace s (fun _ => (0 : H →L[ℂ] H)) 0 := by
  simpa only [traceNorm_zero] using const s (0 : H →L[ℂ] H)

theorem const_smul [CompleteSpace H] [FiniteDimensional ℂ H] (h : UniformTrace s E u) (z : ℂ) :
    UniformTrace s (fun x => z • E x) (‖z‖*u) := by
  obtain ⟨ι,hi,Z,c,hz,hc,he⟩ := h
  refine ⟨ι,hi,fun i => z • Z i,c,?_,hc,?_⟩
  · simpa only [traceNorm_smul (isTraceClass_of_finiteDimensional_domain _),Finset.mul_sum] using
      mul_le_mul_of_nonneg_left hz (norm_nonneg z)
  · intro x hx
    simp only [he x hx,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => smul_comm _ _ _)

end UniformTrace
end HighDimensionalNeumannPolya
