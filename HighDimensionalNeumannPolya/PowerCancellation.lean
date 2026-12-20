module

public import HighDimensionalNeumannPolya.PowerCap

/-! Cancellation of explicit powers when the cutoff parameters are set. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya
namespace PowerCap
variable {D x y S T : ℝ} {n m k : ℕ}

theorem rescale (h : PowerCap D n S x) (hk : S ≤ D^k*T) :
    PowerCap D (n+k) T x := by
  have := h.pos
  refine ⟨h.base,h.nonneg,h.bound.trans ?_⟩
  rw [pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

theorem cancel (h : PowerCap D n S x) (hk : n ≤ k + m) :
    PowerCap D m S ((D^k)⁻¹*x) := by
  have ht := (h.raise hk).bound
  rw [pow_add,mul_assoc] at ht
  have := h.pos
  exact ⟨h.base,mul_nonneg (by positivity) h.nonneg,(inv_mul_le_iff₀ (by positivity)).mpr ht⟩

theorem middle (h : PowerCap D n 1 x) (hx : PowerCap D m S y)
    {p : ℕ} (hk : n+m ≤ k+p) :
    PowerCap D p S (x*(D^k)⁻¹*y) := by
  rw [mul_comm x,mul_assoc]
  exact (h.left hx).cancel hk

theorem divide (h : PowerCap D n S x) (hx : PowerCap D m 1 y) :
    PowerCap D (n+m) S (x*y) := h.right hx

theorem sq_cap (h : PowerCap D n S x) : PowerCap D (n+n) (S^2) (x^2) := by
  simp only [sq]
  exact h.mul h

theorem bound1 (h : PowerCap D n 1 x) : x ≤ D^n := by simpa only [mul_one] using h.bound

end PowerCap
end HighDimensionalNeumannPolya
