module

public import HighDimensionalNeumannPolya.TailPrincipalRows
public import HighDimensionalNeumannPolya.TailCriterion

/-! Approximation of the spatial commutator uniformly in high
dimension. The residual is measured in the Hilbert--Schmidt norm,
the retained part in the trace norm after multiplication by K. -/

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
namespace TailComm
variable {T δ M : ℝ}
open SurfaceBand
variable (Ω : Opens (Point d)) (hf : volume (Ω : Set (Point d)) < ∞)
  {l r : BoundedSymbol (Point d)}
variable {n : ℕ}
open SharpPlane

theorem remainder_displacement (δ : ℝ) (n : ℕ) :
    hilbertSchmidtNorm (remainder Ω hf δ n) ^ 2 =
      ∫ v, (∫ ξ, err δ n ξ (ξ+v)^2) * ‖𝓕 (symbol Ω hf).symbol v‖ ^ 2 := by
  let f := fun z : Point d × Point d =>
    err δ n z.1 z.2 ^ 2 * ‖𝓕 (symbol Ω hf).symbol (z.1-z.2)‖ ^ 2
  obtain ⟨hi,he⟩ := remainder_sq Ω hf δ n
  have hi' := (measurePreserving_prod_add volume volume).integrable_comp_of_integrable hi
  have hshift (ξ : Point d) : (∫ η, f (ξ,η)) = ∫ v, f (ξ,ξ+v) :=
    (integral_add_left_eq_self (μ:=volume) (fun η => f (ξ,η)) ξ).symm
  refine he.trans ?_
  rw [integral_prod f hi]
  simp_rw [hshift]
  rw [integral_integral_swap (f:=fun ξ v => f (ξ,ξ+v)) hi']
  apply integral_congr_ae
  filter_upwards with v
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with ξ
  have hh := congrArg norm (conj_fourier_realSymbol (symbol Ω hf)
    (fun _ => Complex.conj_ofReal _) ξ (ξ+v))
  rw [Complex.norm_conj,add_sub_cancel_left] at hh
  unfold f
  rw [hh]

def price := 32*(1+scale)*cost

theorem price_pos : 0 < price :=
  mul_pos (mul_pos (by norm_num) (add_pos zero_lt_one scale_pos)) cost_pos

theorem remainder_bound (hd : 4 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hn : 1 ≤ δ*width δ n) :
    hilbertSchmidtNorm (remainder Ω hf δ n) ^ 2 ≤
      price * δ * (unitWeyl d * surfaceVolume Ω hf) := by
  have hi := momentum_energy Ω hf
  have hp := scale_pos
  have hw := unitWeyl_pos (d:=d) (by omega)
  rw [remainder_displacement]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ =>
    mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))
    (hi.1.const_mul (32*(1+scale)*δ*unitWeyl d)) ?_).trans ?_
  · filter_upwards with v
    rw [← mul_assoc _ (‖physicalMomentum v‖^2)]
    exact mul_le_mul_of_nonneg_right (row_mass hd hδ hδ' hn v) (sq_nonneg _)
  rw [integral_const_mul,price]
  refine (mul_le_mul_of_nonneg_left hi.2 (by positivity :
    0 ≤ 32*(1+scale)*δ*unitWeyl d)).trans_eq ?_
  ring

theorem parameters {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, ∃ n m : ℕ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ δ*width δ n ∧ price*δ ≤ η ∧
      ∀ d : ℕ, m ≤ d → 4 ≤ d ∧ width δ n ≤ (d:ℝ)/2 := by
  let δ := min 1 (η/price)
  have hp := price_pos
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨n,hn⟩ := exists_nat_ge (1/(δ*δ^2))
  obtain ⟨m,hm⟩ := exists_nat_ge (2*width δ n)
  refine ⟨δ,n,max 4 m,hδ,min_le_left _ _,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)] at hn
    exact hn.trans_eq (by unfold width;ring)
  · rw [mul_comm]
    exact (le_div_iff₀ hp).mp (min_le_right _ _)
  intro d hd
  obtain ⟨hd₁,hd₂⟩ := max_le_iff.mp hd
  exact ⟨hd₁,by linarith only [hm,show (m:ℝ) ≤ d by exact_mod_cast hd₂]⟩

end TailComm

theorem approximateCommutator : ApproximateCommutator := by
  intro η hη
  obtain ⟨δ,n,m,hδ,hδ',hn,hp,hm⟩ := TailComm.parameters hη
  refine ⟨TailComm.totalCharge δ n,TailComm.totalCharge_nonneg δ n,m,?_⟩
  intro X hx
  obtain ⟨hd,hTd⟩ := hm X.d hx
  have hs := TailComm.principal_trace X.Ω.domain X.Ω.volume_lt_top hd hTd
  have hr := TailComm.remainder_bound X.Ω.domain X.Ω.volume_lt_top hd hδ hδ' hn
  rw [X.B_surface]
  refine ⟨TailComm.principal X.Ω.domain X.Ω.volume_lt_top δ n,
    TailComm.remainder X.Ω.domain X.Ω.volume_lt_top δ n,?_,hs.1,hs.2,
    TailComm.remainder_hs _ _ _ _,TailComm.remainder_adj _ _ _ _,hr.trans ?_⟩
  · rw [TailComm.remainder,add_sub_cancel]
    rfl
  exact mul_le_mul_of_nonneg_right hp (mul_pos (unitWeyl_pos X.dim_pos) X.surface_pos).le

end HighDimensionalNeumannPolya
