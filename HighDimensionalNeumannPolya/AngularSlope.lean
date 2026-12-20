module

public import HighDimensionalNeumannPolya.AngularRange

/-! A uniform modulus for the relative counts in every regular row.
The constants do not depend on the domain, frame, or dimension. -/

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
variable {a δ T : ℝ}
open scoped ContDiff
open AngularCountRow

namespace AngularRange
variable (b : AngularRange ε a δ T)
include b

set_option maxHeartbeats 2000000 in
theorem slope :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℕ in atTop,
      ∀ C : GridSource d, 0 < volume (C.Ω : Set (Point d)) →
      C.f = (fun _ => 1) → C.L = 0 →
      ∀ (D : AngularCountRow d) (q : RowDirection d), D.Regular q →
      ∀ (t : ℝ) (ht : δ ≤ t), t ≤ T → ∀ l m : ℝ, 1/2 ≤ l → 1/2 ≤ m →
      |D.error ε b.root (b.bottom.trans_le ht) l C -
        D.error ε b.root (b.bottom.trans_le ht) m C| ≤
        (|l-m| * K * C.mass) * rowDecay ε q := by
  have h₀ : (0:ℝ) < 1/2 := by norm_num
  have hr : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨A,hA,n,hn,ho⟩ :=
    paper_ordinaryDiagonal_signed_density_count_estimates.{0} ε b.root b.bottom b.top h₀
      b.positive b.small b.tiny (primaryDensityCost_nonneg b.positive) 48
      frozenBump_smooth hr frozenBump_one frozenBump_zero_one
  obtain ⟨B,hB,m₀,hm₀,hc⟩ :=
    paper_centralDiagonal_signed_density_count_estimates.{0} ε b.root b.bottom b.top h₀
      b.small (primaryDensityCost_nonneg zero_lt_one) 0
      frozenBump_smooth hr frozenBump_one frozenBump_zero_one
  obtain ⟨H,hH,hcost⟩ := exists_primaryRowCountCost_absorption ε
  refine ⟨(1/2:ℝ)⁻¹^2 * (max A B * H + 1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop m₀] with d hd hd'
  intro C hp hf hL D q hD t ht htT l m hl hm
  let := parametersLaw_probability d b.positive
  have hd₂ : 1 ≤ (d:ℝ)/2 := by
    have h : 4 ≤ (d:ℝ) := by exact_mod_cast hn.trans hd
    linarith only [h]
  have ht' := b.bottom.trans_le ht
  have hmass := C.mass_nonneg hp (hn.trans hd)
  have huv := (D.average q C b.root ht' hd₂ b.positive (h₀.trans_le hl)).sub
    (D.average q C b.root ht' hd₂ b.positive (h₀.trans_le hm))
  apply huv.bound
  filter_upwards [parametersLaw_box d b.positive] with p hp'
  rw [C.unit_trial hf hL]
  obtain ⟨u,v,hu,hv,he,hdb,hdg⟩ := hD.deriv
  obtain ⟨s,hs,hcard⟩ := hD.band
  have he' := hcost q.degree D.s.card hD.card
  let F := |l-m| * (1/2:ℝ)⁻¹^2 * C.mass
  have hF : 0 ≤ F := by unfold F; positivity
  have hi (z L : ℝ) (h : |z| ≤ F * (L*H+1) * rowDecay ε q) (h' : L ≤ max A B) :
      |z| ≤ |l-m| * ((1/2:ℝ)⁻¹^2 * (max A B * H + 1)) * C.mass * rowDecay ε q := by
    refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_right h' hH) 1) hF) (Real.exp_pos _).le).trans_eq ?_)
    unfold F rowDecay
    ac_rfl
  cases q with
  | some k =>
    have hw := primaryWidths_pos b.positive k.1
    have hx := frozenDensity_endpoint hw 0
    have h := ho d hd C.Ω C.fin hp false false k.1 _ (frozenDensity_smooth _ _)
      (frozenDensity_compact hw 0) (fun _ h => baseDensity_derivativeL1 b.positive _ _ h)
      _ _ (by linarith only [hw]) hx.1 hx.2 (RowDirection.ordinary_window k)
      t p.1 (primaryAngularSign k.2) l m u v ht htT hp'.admissible.1.1 hp'.1.2 hl hm hu hv
      _ (RowDirection.reset_bound hp' k.1) (primaryAngularSign_abs k.2)
      D.b D.smooth D.bound hdb hD.active s s hs hs hcard hcard (SignedSlot d) D.s
      D.g D.gs D.gb hdg D.partition
    dsimp only at h
    rw [he] at h
    have hout := abs_le_primaryRowCountCost hF hA.le
      (h.2.trans_eq (by unfold F GridSource.mass; ac_rfl)) he'
    exact hi _ A hout (le_max_left _ _)
  | none =>
    have hx := frozenDensity_endpoint h₀ (3/2)
    have h := hc d hd' C.Ω C.fin hp false false _ (frozenDensity_smooth _ _)
      (frozenDensity_compact h₀ (3/2)) (fun _ h => by
        rw [pow_zero,mul_one]; exact penaltyDensity_derivativeL1 _ h)
      _ _ (by norm_num) hx.1 hx.2 (RowDirection.central_subset (d:=d) (ε:=ε))
      t l m u v ht htT hl hm hu hv p.2 hp'.2 D.b D.smooth D.bound hdb hD.active
      s s hs hs hcard hcard (SignedSlot d) D.s D.g D.gs D.gb hdg D.partition
    dsimp only at h
    rw [he] at h
    have hout := abs_le_primaryRowCountCost hF hB.le
      (h.2.trans_eq (by unfold F GridSource.mass; ac_rfl)) he'
    exact hi _ B hout (le_max_right _ _)

end AngularRange
end HighDimensionalNeumannPolya
