module

public import HighDimensionalNeumannPolya.GridSpectralNormalization

/-! The error after normalization is uniform over the admissible
translations and central penalties. -/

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
open OrdinaryFrozenParameters

theorem norm_sandwich_error {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M T U V : H →L[ℂ] H) {c r : ℝ} (hu : ‖U‖ ≤ c) (hv : ‖V‖ ≤ c) (hr : ‖U-V‖ ≤ r) :
    ‖U*M*U - V*T*V‖ ≤ c * ‖M-T‖ * c + (r * ‖T‖ * c + c * ‖T‖ * r) := by
  have hc := (norm_nonneg _).trans hu
  have hp := (norm_nonneg _).trans hr
  rw [show U*M*U - V*T*V = U*(M-T)*U + ((U-V)*T*U + V*T*(U-V)) by noncomm_ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
  all_goals
    refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _)).trans ?_)
    gcongr

namespace Quadrature
variable (Q : Quadrature A) (M : Q.space →L[ℂ] Q.space) (T : FreeL2 d →L[ℂ] FreeL2 d)

def err (ε : ℝ≥0) (t : ℝ) :=
  let r := meshPrice ε t |Q.radius|
  t⁻¹ * ‖Q.lift M-T‖ * t⁻¹ + (r*‖T‖*t⁻¹ + t⁻¹*‖T‖*r)

theorem err_nonneg (ε : ℝ≥0) (ht : 0 < t) : 0 ≤ Q.err M T ε t := by
  have hp := inverseSymbolLipschitzBound_nonneg ε ht
  dsimp only [err,meshPrice]
  positivity

theorem normalized_bound (hd : 1 ≤ (d:ℝ)/2) (ht : 0 < t)
    (p : OrdinaryFrozenParameters d ε) :
    ‖Q.lift (Q.normalized t p M) - normalizedRow ht T p‖ ≤ Q.err M T ε t := by
  rw [Q.normalized_lift ht p]
  exact norm_sandwich_error _ _ _ _ (p.replace_norm ht Q) (p.inverse_norm ht) (p.mesh_le ht Q hd)

end Quadrature

theorem GridLimit.err {M : GridSequence R} {T : FreeL2 d →L[ℂ] FreeL2 d}
    (h : GridLimit R M T) (hf : Fine R) (ε : ℝ≥0) (t : ℝ) :
    Tendsto (fun n => (R n).err (M n) T ε t) atTop (𝓝 0) := by
  have hm : Tendsto (fun n => meshPrice ε t |(R n).radius|) atTop (𝓝 0) := by
    unfold Fine at hf
    simpa only [meshPrice,abs_zero,mul_zero] using
      (hf.abs.const_mul (2 * Real.pi)).const_mul (inverseSymbolLipschitzBound ε t)
  have hu := tendsto_iff_norm_sub_tendsto_zero.mp h
  simpa only [Quadrature.err,zero_mul,mul_zero,add_zero] using!
    (((hu.const_mul t⁻¹).mul_const t⁻¹).add
      (((hm.mul_const ‖T‖).mul_const t⁻¹).add (hm.const_mul (t⁻¹*‖T‖))))

end HighDimensionalNeumannPolya
