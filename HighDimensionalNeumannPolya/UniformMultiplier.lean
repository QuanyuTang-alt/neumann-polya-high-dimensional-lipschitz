module

public import HighDimensionalNeumannPolya.UniformTraceScalars

/-! An algebra of variable multipliers acting on parameter-independent
trace expansions. The second bound is a commutator trace bound. -/

@[expose] public noncomputable section
open Set
namespace HighDimensionalNeumannPolya
variable {P H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {s : Set P} {U : H →L[ℂ] H} {A B : P → H →L[ℂ] H} {a b u v : ℝ}

structure UniformMultiplier (s : Set P) (U : H →L[ℂ] H) (A : P → H →L[ℂ] H)
    (a u : ℝ) : Prop where
  pos : 0 ≤ a
  left : ∀ {E w}, UniformTrace s E w → UniformTrace s (fun x => A x * E x) (a*w)
  right : ∀ {E w}, UniformTrace s E w → UniformTrace s (fun x => E x * A x) (a*w)
  comm : UniformTrace s (fun x => U*A x - A x*U) u

namespace UniformMultiplier

theorem const [CompleteSpace H] [FiniteDimensional ℂ H] (s : Set P) (U D : H →L[ℂ] H) :
    UniformMultiplier s U (fun _ => D) ‖D‖ (traceNorm (U*D-D*U)) :=
  ⟨norm_nonneg _,fun h => h.mul_left D,fun h => h.mul_right D,
    UniformTrace.const _ _⟩

theorem mono (h : UniformMultiplier s U A a u) (ha : a ≤ b) (hu : u ≤ v) :
    UniformMultiplier s U A b v :=
  ⟨h.pos.trans ha,fun k => (h.left k).mono (mul_le_mul_of_nonneg_right ha k.nonneg),
    fun k => (h.right k).mono (mul_le_mul_of_nonneg_right ha k.nonneg),h.comm.mono hu⟩

theorem smul (h : UniformMultiplier s U A a u) {c : P → ℂ} (hc : ∀ x ∈ s, ‖c x‖ ≤ 1) :
    UniformMultiplier s U (fun x => c x • A x) a u := by
  refine ⟨h.pos,?_,?_,?_⟩
  · intro E w he
    simpa only [smul_mul_assoc] using (h.left he).smul hc
  · intro E w he
    simpa only [mul_smul_comm] using (h.right he).smul hc
  · simpa only [smul_mul_assoc,mul_smul_comm,smul_sub] using h.comm.smul hc

theorem add (h : UniformMultiplier s U A a u) (k : UniformMultiplier s U B b v) :
    UniformMultiplier s U (fun x => A x + B x) (a+b) (u+v) := by
  refine ⟨add_nonneg h.pos k.pos,?_,?_,?_⟩
  · intro E w he
    simpa only [add_mul] using (h.left he).add (k.left he)
  · intro E w he
    simpa only [add_mul,mul_add] using (h.right he).add (k.right he)
  · apply (h.comm.add k.comm).congr
    intro x _
    rw [mul_add,add_mul]
    abel

theorem mul (h : UniformMultiplier s U A a u) (k : UniformMultiplier s U B b v) :
    UniformMultiplier s U (fun x => A x * B x) (a*b) (b*u+a*v) := by
  refine ⟨mul_nonneg h.pos k.pos,?_,?_,?_⟩
  · intro E w he
    simpa only [mul_assoc] using h.left (k.left he)
  · intro E w he
    rw [mul_comm a b]
    simpa only [mul_assoc] using k.right (h.right he)
  · apply ((k.right h.comm).add (h.left k.comm)).congr
    intro x _
    simp only [sub_mul,mul_sub,mul_assoc]
    abel

theorem zero (s : Set P) (U : H →L[ℂ] H) :
    UniformMultiplier s U (fun _ => 0) 0 0 := by
  refine ⟨le_rfl,?_,?_,?_⟩
  · intro E w _
    simpa only [zero_mul] using UniformTrace.zero s H
  · intro E w _
    simpa only [zero_mul,mul_zero] using UniformTrace.zero s H
  · simpa only [zero_mul,mul_zero,sub_zero] using UniformTrace.zero s H

theorem sum {ι : Type} (t : Finset ι) (A : ι → P → H →L[ℂ] H) {u v : ι → ℝ}
    (h : ∀ i ∈ t, UniformMultiplier s U (A i) (u i) (v i)) :
    UniformMultiplier s U (fun x => ∑ i ∈ t, A i x) (∑ i ∈ t, u i) (∑ i ∈ t, v i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero s U
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end UniformMultiplier
end HighDimensionalNeumannPolya
