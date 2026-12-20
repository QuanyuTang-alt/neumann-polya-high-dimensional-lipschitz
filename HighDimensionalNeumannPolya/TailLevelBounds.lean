module

public import HighDimensionalNeumannPolya.TailLevelMass
public import HighDimensionalNeumannPolya.TailHeatCompare

/-! First choose the heat time and then the spectral threshold.
This is uniform over the domain and the ambient dimension. -/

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
namespace TailHeat
variable {β t δ : ℝ}

theorem absorb {p V S H A B : ℝ} (hβ : 0 < β) (ht : 0 < t) (ht' : t ≤ 1)
    (hs : 0 < S) (hv : 0 ≤ V)
    (ha : A ≤ β*t^2/20) (hb : B ≤ β*t^2/20)
    (hm : β*p ≤ A*V + B*S) (hl : V ≤ p + 4*S) (hh : t*H ≤ t^2*V + p) :
    V ≤ 5*S ∧ H < 7*t*S := by
  have hp : p ≤ (t^2/20)*(V+S) := by
    apply (mul_le_mul_iff_right₀ hβ).mp
    refine hm.trans ((add_le_add (mul_le_mul_of_nonneg_right ha hv)
      (mul_le_mul_of_nonneg_right hb hs.le)).trans_eq ?_)
    ring
  have hV : V ≤ 5*S := by
    have he := hp.trans (mul_le_mul_of_nonneg_right
      (show t^2/20 ≤ 1/20 by nlinarith) (add_nonneg hv hs.le))
    linarith only [he,hl,hs]
  refine ⟨hV,(mul_lt_mul_iff_right₀ ht).mp ?_⟩
  have ha' := mul_le_mul_of_nonneg_left hV (sq_nonneg t)
  linarith only [hp,ha',hh,show 0 < t^2*S by positivity]

theorem parameters (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ (t : ℝ) (b : ℝ≥0) (q₀ : ℝ), 0 < t ∧ t ≤ 1 ∧ 7*t ≤ δ ∧
      0 < (b:ℝ) ∧ b ≤ 1/8 ∧ 2*price*b ≤ β*t^2/20 ∧ 0 < q₀ ∧
      ∀ q : ℝ, q ≤ q₀ → 2*q*cost b ≤ β*t^2/20 := by
  let t := min 1 (δ/7)
  have ht : 0 < t := by unfold t; positivity
  have hp := price_pos
  let b : ℝ≥0 := ⟨min (1/8) (β*t^2/20/(2*price)),by positivity⟩
  have hb : 0 < (b:ℝ) := by change 0 < min _ _;positivity
  have h₁ : b ≤ 1/8 := by
    change (b:ℝ) ≤ ((1/8 : ℝ≥0) : ℝ)
    push_cast
    exact min_le_left _ _
  have hc := cost_pos b
  refine ⟨t,b,β*t^2/20/(2*cost b),ht,min_le_left _ _,
    by linarith only [show t ≤ δ/7 from min_le_right _ _],hb,h₁,?_,by positivity,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2*price)).mp (min_le_right _ _)
  intro q hq
  have he := (le_div_iff₀ (by positivity : 0 < 2*cost b)).mp hq
  linarith only [he]

end TailHeat
end HighDimensionalNeumannPolya
