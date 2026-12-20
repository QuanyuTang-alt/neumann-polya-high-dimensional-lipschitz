module

public import HighDimensionalNeumannPolya.PhysicalTailSupport
public import HighDimensionalNeumannPolya.OriginalAngularSupportVolume

/-!
Physical symbols supported on the manuscript's full region X ≥ -1.
Closed angular support is retained by actual directional derivatives.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourcePolynomialBase (ε : ℝ≥0) (t : ℝ) (e ξ : Point d) : ℝ :=
  1 + max (frozenXSymbol ε ((d : ℝ) / 2) t ξ) 0 +
    regularization ε ξ + |⟪physicalMomentum ξ, e⟫_ℝ|

theorem sourcePolynomialBase_one_le (ε : ℝ≥0) (t : ℝ) (e ξ : Point d) :
    1 ≤ sourcePolynomialBase ε t e ξ := by
  unfold sourcePolynomialBase
  linarith only [le_max_right (frozenXSymbol ε ((d : ℝ) / 2) t ξ) 0,
    regularization_nonneg ε ξ, abs_nonneg ⟪physicalMomentum ξ, e⟫_ℝ]

theorem sourcePolynomialBase_nonneg (ε : ℝ≥0) (t : ℝ) (e ξ : Point d) :
    0 ≤ sourcePolynomialBase ε t e ξ :=
  (by norm_num : (0 : ℝ) ≤ 1).trans (sourcePolynomialBase_one_le ε t e ξ)

def SourcePolynomialControl (ε : ℝ≥0) (t : ℝ) (N : ℕ) (C : ℝ)
    (f : Point d → ℝ) : Prop :=
  ∀ e : Point d, ‖e‖ = 1 → ∀ ξ : Point d,
    -1 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ →
      |f (physicalMomentum ξ)| ≤ C * sourcePolynomialBase ε t e ξ ^ N ∧
        |fderiv ℝ f (physicalMomentum ξ) e| ≤ C * sourcePolynomialBase ε t e ξ ^ N

def PhysicalSourceSupported (ε : ℝ≥0) (t : ℝ) (f : Point d → ℝ) : Prop :=
  ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y < -1 → f y = 0

def PhysicalBandSupported (s : Finset (Fin d)) (f : Point d → ℝ) : Prop :=
  ∀ y, y ∉ coordinateBand s (1 / 5) → f y = 0

theorem fderiv_zero_outside_closed {A : Set (Point d)} {f : Point d → ℝ}
    (hA : IsClosed A) (hf : ∀ y, y ∉ A → f y = 0) {y : Point d} (hy : y ∉ A) :
    fderiv ℝ f y = 0 := by
  have he : f =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [hA.isOpen_compl.mem_nhds hy] with z hz
    exact hf z hz
  rw [he.fderiv_eq]
  change fderiv ℝ (Function.const (Point d) (0 : ℝ)) y = 0
  rw [fderiv_const]
  rfl

theorem isClosed_coordinateBand (s : Finset (Fin d)) (q : ℝ) :
    IsClosed (coordinateBand s q) := by
  change IsClosed {y : Point d | ∀ i ∈ s, |y i| ≤ q}
  simp only [ofPred_forall]
  exact isClosed_iInter (fun i => isClosed_iInter (fun _ => isClosed_le
    (by fun_prop : Continuous (fun y : Point d => |y i|)) continuous_const))

theorem PhysicalBandSupported.fderiv_zero {s : Finset (Fin d)} {f : Point d → ℝ}
    (hs : PhysicalBandSupported s f) {y : Point d} (hy : y ∉ coordinateBand s (1 / 5)) :
    fderiv ℝ f y = 0 :=
  fderiv_zero_outside_closed (isClosed_coordinateBand s _) hs hy

theorem PhysicalSourceSupported.shift {ε : ℝ≥0} {t : ℝ} {f : Point d → ℝ}
    (hs : PhysicalSourceSupported ε t f) :
    PhysicalSupported ε (t + 1) f := by
  intro y hy
  apply hs y
  unfold physicalXSymbol at hy ⊢
  linarith

theorem PhysicalSourceSupported.fderiv_zero {ε : ℝ≥0} {t : ℝ} {f : Point d → ℝ}
    (hs : PhysicalSourceSupported ε t f) (y : Point d)
    (hy : physicalXSymbol ε ((d : ℝ) / 2) t y < -1) :
    fderiv ℝ f y = 0 := by
  apply hs.shift.fderiv_zero y
  unfold physicalXSymbol at hy ⊢
  linarith

theorem PhysicalSourceSupported.mul_right {ε : ℝ≥0} {t : ℝ} {f : Point d → ℝ}
    (hs : PhysicalSourceSupported ε t f) (g : Point d → ℝ) :
    PhysicalSourceSupported ε t (fun y => f y * g y) := by
  intro y hy
  change f y * g y = 0
  rw [hs y hy, zero_mul]

theorem PhysicalBandSupported.mul_right {s : Finset (Fin d)} {f : Point d → ℝ}
    (hs : PhysicalBandSupported s f) (g : Point d → ℝ) :
    PhysicalBandSupported s (fun y => f y * g y) := by
  intro y hy
  change f y * g y = 0
  rw [hs y hy, zero_mul]

theorem PhysicalSourceSupported.square_bounds {ε : ℝ≥0} {t C : ℝ} {N : ℕ}
    {f : Point d → ℝ} (hs : PhysicalSourceSupported ε t f)
    (hc : SourcePolynomialControl ε t N C f)
    (e : Point d) (he : ‖e‖ = 1) (ξ : Point d) :
    physicalRealSymbol f ξ ^ 2 ≤ C ^ 2 * originalFrequencyVolumeWeight ε (2 * N) 0 t e ξ ∧
      (fderiv ℝ f (physicalMomentum ξ) e) ^ 2 ≤
        C ^ 2 * originalFrequencyVolumeWeight ε (2 * N) 0 t e ξ := by
  by_cases hx : -1 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ
  · obtain ⟨hv, hd⟩ := hc e he ξ hx
    have hv₂ := pow_le_pow_left₀ (abs_nonneg _) hv 2
    have hd₂ := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [originalFrequencyVolumeWeight_literal, ite_eq_left hx, zero_mul,
      Real.exp_zero, mul_one]
    constructor
    · simpa only [physicalRealSymbol, sourcePolynomialBase, sq_abs, mul_pow,
        ← pow_mul, Nat.mul_comm] using hv₂
    · simpa only [sourcePolynomialBase, sq_abs, mul_pow, ← pow_mul, Nat.mul_comm] using hd₂
  · have hx' : physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum ξ) < -1 := by
      rw [physicalXSymbol_physicalMomentum]
      exact lt_of_not_ge hx
    rw [physicalRealSymbol, hs _ hx', hs.fderiv_zero _ hx']
    constructor <;> simp only [zero_pow (by decide : 2 ≠ 0), zero_apply] <;>
      exact mul_nonneg (sq_nonneg _) (originalFrequencyVolumeWeight_nonneg ε (2 * N) 0 t e ξ)

end HighDimensionalNeumannPolya
