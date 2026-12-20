module

public import HighDimensionalNeumannPolya.GridDirectionalTests
public import HighDimensionalNeumannPolya.TrialCommEstimates

/-! All the input estimates for quadrature hold uniformly in the
domain and time, for one choice of constants. The fineness of the
quadrature will be chosen separately for each concrete problem. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open BandVolumes GridPrecision Filter

theorem band_precision (ε : ℝ≥0) (T L K : ℝ) :
    ∃ P : GridPrecision, P.a = bandRate ε ∧ P.b = 1/128 ∧
      frozenOverlapMassBound ε 6 T ≤ P.K ∧
      (primaryRotationDerivativeBound:ℝ)^2 * angularMass ε T ≤ P.K ∧
      angularMass ε T < P.K ∧ finalConstant ε T L K < P.K := by
  obtain ⟨x,hx⟩ := exists_gt (max (max 0 (frozenOverlapMassBound ε 6 T))
    (max ((primaryRotationDerivativeBound:ℝ)^2 * angularMass ε T)
      (max (angularMass ε T) (finalConstant ε T L K))))
  simp only [max_lt_iff] at hx
  exact ⟨⟨x,_,1/128,hx.1.1,bandRate_pos ε,bandRate_le ε,by norm_num⟩,rfl,rfl,
    hx.1.2.le,hx.2.1.le,hx.2.2.1,hx.2.2.2⟩

set_option maxHeartbeats 1000000 in
theorem uniform_integralTests {ε : ℝ≥0} {a T : ℝ} (hε : (ε:ℝ) ≤ 1/1000)
    (ha : 0 < a) (hT : 0 ≤ T) (L : ℝ) :
    ∃ P : GridPrecision, ∀ᶠ d : ℕ in atTop, ∀ C : GridSource d,
      C.L = L → 0 < volume (C.Ω : Set (Point d)) → 0 < C.S →
      ∀ U : OrthogonalFrame d, ∀ t, 0 ≤ t → t ≤ T → P.IntegralTests C U ε a t := by
  obtain ⟨K,hK,hh⟩ := slotCommPower_uniform ε ha hT
  obtain ⟨P,hr,hb,h₀,h₁,h₂,h₃⟩ := band_precision ε T L K
  have hd (x : ℝ) : ∀ᶠ d : ℕ in atTop, x < (d:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop x)
  refine ⟨P,?_⟩
  filter_upwards [hh,bandVolumes_eventually ε hT,hd 100,hd transitionFourierCost,
    hd rotationTraceConstant,hd (sourceConstant L),hd (2*(T+2)),hd (frozenOverlapMassBound ε 6 T),
    hd (boundaryConstant ε T L K)] with d hcomm hv hlarge htr hrot hL hrad hvol hloss C he hp hs U t ht ht'
  obtain ⟨e,h⟩ := hv t ht ht'
  have hp' : 0 < volume ((C.rotate U).Ω : Set (Point d)) := by
    change 0 < volume (orthogonalDomain (frameIsometry U).symm C.Ω : Set (Point d))
    rw [orthogonalDomain_volume]
    exact hp
  obtain ⟨hf,hi⟩ := hcomm t ht ht' (C.rotate U) hp'
  have hm := h.moment_tests hr h₀ hs U
  have hw := unitWeyl_pos h.dim
  have hx (i : SignedSlot d) : angularMass ε T * slotDecay (1/64) i * unitWeyl d <
      (P.size (unitWeyl d) i)^2 := by
    rw [P.size_sq h.dim,hb,← decay_sq]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h₂ (slotDecay_pos _ _)) hw
  refine ⟨hlarge.le,htr.le,hrot.le,by rw [he]; exact hL.le,
    fun _ hξ => trialBand_radius hε ht (by linarith only [hrad,ht']) hξ,
    h.band_volume.trans (mul_le_mul_of_nonneg_right hvol.le hw.le),?_,hm,
    fun i => (h.endpoint_root a i).trans_lt (hx i),
    fun i => (h.endpoint_x a i).trans_lt (hx i),
    fun i => (h.endpoint_three a i).trans_lt (hx i),h.line_test hr hb h₁ hs a U,?_⟩
  · refine (h.boundary_estimate ha hK (C.rotate U) hf).trans_lt ?_
    rw [C.rotate_S,show (C.rotate U).L = L from he]
    exact mul_lt_mul_of_pos_right (hloss.trans_le (le_self_pow₀ (by linarith only [hlarge])
      (by decide))) (mul_pos hs hw)
  intro i
  refine (h.final_estimate ha hK (C.rotate U) i (hi i)).trans_lt ?_
  rw [C.rotate_S,show (C.rotate U).L = L from he,hb,← decay_sq]
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h₃ (slotDecay_pos _ _))
    (mul_pos hs hw)).trans_eq (by ring)

end HighDimensionalNeumannPolya
