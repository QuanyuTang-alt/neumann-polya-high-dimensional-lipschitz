module

public import HighDimensionalNeumannPolya.SurfaceMass
public import HighDimensionalNeumannPolya.SurfaceLoss
public import HighDimensionalNeumannPolya.TailDecomposition

/-! The small-tail criterion. The trace-class estimate may cost an
arbitrarily large constant depending on the requested accuracy. -/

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
open SurfaceBand SharpPlane

def ApproximateCommutator : Prop :=
  ∀ η : ℝ, 0 < η → ∃ L : ℝ, 0 ≤ L ∧ ∃ n : ℕ, ∀ X : NormalizedDomain, n ≤ X.d →
    ∃ S R : FreeL2 X.d →L[ℂ] FreeL2 X.d,
    U X.Ω.domain X.Ω.volume_lt_top * sharpX X.d - sharpX X.d * U X.Ω.domain X.Ω.volume_lt_top =
      S + R ∧ IsTraceClass (S * sharpK X.d) ∧ traceNorm (S * sharpK X.d) ≤ L * X.B ∧
      IsHilbertSchmidt R ∧ R.adjoint = -R ∧ hilbertSchmidtNorm R ^ 2 ≤ η * X.B

namespace NormalizedDomain

def lossConstant := 512 * scale

theorem lossConstant_pos : 0 < lossConstant :=
  mul_pos (by norm_num) scale_pos

theorem absorb_tail {T B D L l r g h ε q : ℝ} (hε : 0 < ε) (hB : 0 < B)
    (hD : 0 < D) (hL : 0 ≤ L) (_hq : 0 < q) (hq' : q ≤ (ε/(8*(D+L)))^2)
    (he : T ≤ Real.sqrt q * (D*B + L*B) + l*r + g*h)
    (ht : l^2 = T) (hr : r^2 ≤ ε/8*B)
    (hg : g^2 ≤ ((ε/8)^2/D)*B) (hh : h^2 ≤ D*B) :
    T / B < ε := by
  have hs : Real.sqrt q ≤ ε/(8*(D+L)) :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,hq'⟩
  have h₁ : Real.sqrt q * (D*B + L*B) ≤ ε/8*B := by
    refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq ?_
    have hd : 0 < D+L := by positivity
    field_simp
  have h₂ : g*h ≤ ε/8*B := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    refine (mul_le_mul hg hh (sq_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  apply (div_lt_iff₀ hB).mpr
  nlinarith only [h₁,h₂,ht,hr,he,sq_nonneg (l-r),mul_pos hε hB]

set_option maxHeartbeats 800000 in
theorem tail_uniform (hc : ApproximateCommutator) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∃ n : ℕ, ∀ X : NormalizedDomain, n ≤ X.d → X.excess ≤ 1 →
      ∀ q : ℝ, 0 < q → q ≤ q₀ → X.tail q / X.B < ε := by
  have hp := lossConstant_pos
  obtain ⟨L,hL,n,hn⟩ := hc (ε/8) (by positivity)
  obtain ⟨q₁,hq₁,m,hm⟩ := small_cap (show 0 < (ε/8)^2/lossConstant by positivity)
  refine ⟨min q₁ ((ε/(8*(lossConstant+L)))^2),by positivity,max 4 (max n m),?_⟩
  intro X hd he q hq hq'
  obtain ⟨hd₁,h₀⟩ := max_le_iff.mp hd
  obtain ⟨hd₂,hd₃⟩ := max_le_iff.mp h₀
  obtain ⟨hq₂,hq₃⟩ := le_min_iff.mp hq'
  obtain ⟨S,R,hs,ht,hb,hr,hg,hr'⟩ := hn X hd₂
  obtain ⟨h₁,h₂⟩ := loss_trace X.Ω.domain X.Ω.volume_lt_top hd₁
  obtain ⟨h₃,h₄⟩ := loss_hs X.Ω.domain X.Ω.volume_lt_top hd₁
  have hv := hm X hd₃ he q hq hq₂
  have hh := X.tail_decomposition hq (cover X.Ω.domain X.Ω.volume_lt_top) hs h₁ ht hr hg h₃
  rw [← show X.B = unitWeyl X.d * surfaceVolume X.Ω.domain X.Ω.volume_lt_top
    from X.B_surface] at h₂ h₄
  refine absorb_tail hε X.B_pos hp hL hq hq₃ ?_ (X.J_sq hq) hr' hv h₄
  exact hh.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add h₂ hb) (Real.sqrt_nonneg _)) le_rfl) le_rfl)

end NormalizedDomain

theorem smallTail_of_approximateCommutator (hc : ApproximateCommutator) : SmallVarianceTail := by
  intro X hd he q hq ht
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n =>
      ha.trans_le (div_nonneg ((X n).tail_nonneg _) (X n).B_pos.le)
  intro ε hε
  obtain ⟨q₀,hq₀,m,hm⟩ := NormalizedDomain.tail_uniform hc hε
  filter_upwards [hd.eventually (eventually_ge_atTop m),ht.eventually (ge_mem_nhds hq₀)]
    with n hn hn'
  exact hm _ hn (he n) _ (hq n) hn'

end HighDimensionalNeumannPolya
