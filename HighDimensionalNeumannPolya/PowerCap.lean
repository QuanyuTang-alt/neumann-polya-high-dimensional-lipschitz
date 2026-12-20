module

public import HighDimensionalNeumannPolya.FiniteTraceInequalities

/-! Recording the power of a common large parameter separately from
the physical normalization of a bound. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya

structure PowerCap (D : ℝ) (n : ℕ) (S x : ℝ) : Prop where
  base : 2 ≤ D
  nonneg : 0 ≤ x
  bound : x ≤ D^n * S

namespace PowerCap
variable {D S T x y : ℝ} {n m : ℕ}

theorem of_le (hd : 2 ≤ D) (hx : 0 ≤ x) (hu : x ≤ D) : PowerCap D 1 1 x :=
  ⟨hd,hx,by rwa [pow_one,mul_one]⟩

theorem unit (hd : 2 ≤ D) (hs : 0 ≤ S) : PowerCap D 0 S S :=
  ⟨hd,hs,by rw [pow_zero,one_mul]⟩

theorem val (hd : 2 ≤ D) (n : ℕ) : PowerCap D n 1 (D^n) :=
  ⟨hd,pow_nonneg (by linarith) _,by rw [mul_one]⟩

theorem pos (h : PowerCap D n S x) : 0 < D := by linarith only [h.base]
theorem one_le (h : PowerCap D n S x) : 1 ≤ D := by linarith only [h.base]
theorem scale (h : PowerCap D n S x) : 0 ≤ S :=
  nonneg_of_mul_nonneg_right (h.nonneg.trans h.bound) (pow_pos h.pos _)

theorem mono (h : PowerCap D n S x) (hy : 0 ≤ y) (hh : y ≤ x) : PowerCap D n S y :=
  ⟨h.base,hy,hh.trans h.bound⟩

theorem raise (h : PowerCap D n S x) (hn : n ≤ m) : PowerCap D m S x :=
  ⟨h.base,h.nonneg,h.bound.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.one_le hn) h.scale)⟩

theorem add (h : PowerCap D n S x) (k : PowerCap D m S y) :
    PowerCap D (max n m + 1) S (x+y) := by
  have h₁ := h.raise (le_max_left n m)
  have h₂ := k.raise (le_max_right n m)
  refine ⟨h.base,add_nonneg h.nonneg k.nonneg,(add_le_add h₁.bound h₂.bound).trans ?_⟩
  rw [← two_mul,pow_succ,mul_comm _ D,mul_assoc]
  exact mul_le_mul_of_nonneg_right h.base (h₁.nonneg.trans h₁.bound)

theorem mul (h : PowerCap D n S x) (k : PowerCap D m T y) :
    PowerCap D (n+m) (S*T) (x*y) := by
  refine ⟨h.base,mul_nonneg h.nonneg k.nonneg,
    (mul_le_mul h.bound k.bound k.nonneg (h.nonneg.trans h.bound)).trans_eq ?_⟩
  rw [pow_add,mul_mul_mul_comm]

theorem left (h : PowerCap D n 1 x) (k : PowerCap D m S y) :
    PowerCap D (n+m) S (x*y) := by simpa only [one_mul] using h.mul k

theorem right (h : PowerCap D n S x) (k : PowerCap D m 1 y) :
    PowerCap D (n+m) S (x*y) := by simpa only [mul_one] using h.mul k

theorem pow (h : PowerCap D n 1 x) (m : ℕ) : PowerCap D (n*m) 1 (x^m) := by
  refine ⟨h.base,pow_nonneg h.nonneg _,(pow_le_pow_left₀ h.nonneg h.bound m).trans_eq ?_⟩
  rw [pow_mul,mul_one,mul_one]

theorem sum {ι : Type} {s : Finset ι} {f : ι → ℝ} (h : PowerCap D n 1 s.card)
    (hf : ∀ i ∈ s, PowerCap D m S (f i)) (hs : 0 ≤ S) :
    PowerCap D (n+m) S (∑ i ∈ s, f i) := by
  refine ⟨h.base,Finset.sum_nonneg (fun i hi => (hf i hi).nonneg),
    (Finset.sum_le_sum (fun i hi => (hf i hi).bound)).trans ?_⟩
  rw [Finset.sum_const,nsmul_eq_mul,pow_add,mul_assoc]
  have := h.pos
  exact mul_le_mul_of_nonneg_right (by simpa using h.bound) (by positivity)

end PowerCap
end HighDimensionalNeumannPolya
