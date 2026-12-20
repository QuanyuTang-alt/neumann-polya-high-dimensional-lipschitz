module

public import HighDimensionalNeumannPolya.HilbertRows

/-! Finite linear combinations and uniqueness of row operators. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {q : ℝ} {Ω : Opens (Point d)}
namespace HasHilbertRows
variable {A B : FreeL2 d →L[ℂ] FreeL2 d} {k l : Point d → Point d → ℂ}

theorem unique (h : HasHilbertRows A k) (g : HasHilbertRows B k) : A = B := by
  obtain ⟨_,a,ha,hk⟩ := h
  obtain ⟨_,b,hb,hl⟩ := g
  have he : a = b := funext fun ξ => Lp.ext ((hk ξ).trans (hl ξ).symm)
  ext1 f
  apply Lp.ext
  rw [he] at ha
  exact (ha f).trans (hb f).symm

theorem zero : HasHilbertRows (d:=d) 0 (fun _ _ => 0) := by
  refine ⟨measurable_const,fun _ => 0,?_,?_⟩
  · intro f
    simpa only [zero_apply,inner_zero_left] using!
      (Lp.coeFn_zero ℂ 2 (volume (α:=Point d)))
  intro ξ
  simpa only [map_zero] using! (Lp.coeFn_zero ℂ 2 (volume (α:=Point d)))

theorem add (h : HasHilbertRows A k) (g : HasHilbertRows B l) :
    HasHilbertRows (A+B) (fun ξ η => k ξ η + l ξ η) := by
  simpa only [zero_sub,sub_neg_eq_add] using h.sub (zero.sub g)

theorem smul (h : HasHilbertRows A k) (c : ℂ) :
    HasHilbertRows (c • A) (fun ξ η => c * k ξ η) := by
  obtain ⟨hm,a,ha,hk⟩ := h
  refine ⟨measurable_const.mul hm,fun ξ => (starRingEnd ℂ) c • a ξ,?_,?_⟩
  · intro f
    filter_upwards [Lp.coeFn_smul c (A f),ha f] with ξ h₁ h₂
    rw [smul_apply,h₁,Pi.smul_apply,h₂,smul_eq_mul,inner_smul_left,starRingEnd_self_apply]
  intro ξ
  filter_upwards [Lp.coeFn_smul ((starRingEnd ℂ) c) (a ξ),hk ξ] with η h₁ h₂
  rw [h₁,Pi.smul_apply,h₂,smul_eq_mul,map_mul]

theorem sum {ι : Type*} {A : ι → FreeL2 d →L[ℂ] FreeL2 d}
    {k : ι → Point d → Point d → ℂ} (s : Finset ι) (h : ∀ i, HasHilbertRows (A i) (k i)) :
    HasHilbertRows (∑ i ∈ s, A i) (fun ξ η => ∑ i ∈ s, k i ξ η) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

theorem bracket (h : HasHilbertRows A k) (m : BoundedSymbol (Point d)) :
    HasHilbertRows (A * m.operator volume - m.operator volume * A)
      (fun ξ η => (m.symbol η - m.symbol ξ) * k ξ η) := by
  apply ((h.right m).sub (h.left m)).congr
  intro ξ η
  ring

end HasHilbertRows
end HighDimensionalNeumannPolya
