module

public import HighDimensionalNeumannPolya.AngularRange

/-! At the unit threshold a general admissible spatial cutoff
has a relative count bounded by a summable multiple of the heat loss. -/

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
theorem cutoff :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℕ in atTop,
      ∀ C : GridSource d, 0 < volume (C.Ω : Set (Point d)) →
      ∀ (D : AngularCountRow d) (q : RowDirection d), D.Regular q →
      ∀ (t : ℝ) (ht : δ ≤ t), t ≤ T →
      |D.error ε b.root (b.bottom.trans_le ht) 1 C| ≤
        ((cutoffTraceSpatialWeight C.L + 1) * K * C.mass) * rowDecay ε q := by
  have h₀ : (0:ℝ) < 1/2 := by norm_num
  have hr : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨A,hA,n,hn,ho⟩ :=
    paper_ordinaryDiagonal_cutoff_classical_density_count_estimate.{0} ε b.root b.bottom b.top
      zero_lt_one b.positive b.small b.tiny (primaryDensityCost_nonneg b.positive) 48
      frozenBump_smooth hr frozenBump_one frozenBump_zero_one
  obtain ⟨B,hB,m₀,hm₀,hc⟩ :=
    paper_centralDiagonal_cutoff_classical_density_count_estimate.{0} ε b.root b.bottom b.top
      zero_lt_one b.small (primaryDensityCost_nonneg zero_lt_one) 0
      frozenBump_smooth hr frozenBump_one frozenBump_zero_one
  obtain ⟨H,hH,hcost⟩ := exists_primaryRowCountCost_absorption ε
  refine ⟨max (A / Real.pi) (B / Real.pi) * H + 1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop m₀] with d hd hd'
  intro C hp D q hD t ht htT
  let := parametersLaw_probability d b.positive
  have hd₂ : 1 ≤ (d:ℝ)/2 := by
    have h : 4 ≤ (d:ℝ) := by exact_mod_cast hn.trans hd
    linarith only [h]
  have hmass := C.mass_nonneg hp (hn.trans hd)
  apply (D.average q C b.root (b.bottom.trans_le ht) hd₂ b.positive zero_lt_one).bound
  filter_upwards [parametersLaw_box d b.positive] with p hp'
  obtain ⟨u,v,hu,hv,he,hdb,hdg⟩ := hD.deriv
  obtain ⟨s,hs,hcard⟩ := hD.band
  have he' := hcost q.degree D.s.card hD.card
  let F := (cutoffTraceSpatialWeight C.L + 1) * C.mass
  have hw₀ := cutoffTraceSpatialWeight_nonneg C.nonneg
  have hF : 0 ≤ F := by unfold F; positivity
  have hi (z L : ℝ) (h : |z| ≤ F * (L*H+1) * rowDecay ε q)
      (h' : L ≤ max (A / Real.pi) (B / Real.pi)) :
      |z| ≤ (cutoffTraceSpatialWeight C.L + 1) *
        (max (A / Real.pi) (B / Real.pi) * H + 1) * C.mass * rowDecay ε q := by
    refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_right h' hH) 1) hF) (Real.exp_pos _).le).trans_eq ?_)
    unfold F rowDecay
    ac_rfl
  cases q with
  | some k =>
    have hw := primaryWidths_pos b.positive k.1
    have hx := frozenDensity_endpoint hw 0
    have h := ho d hd C.Ω C.fin hp C.L C.nonneg C.f C.cut k.1 _ (frozenDensity_smooth _ _)
      (frozenDensity_compact hw 0) (fun _ h => baseDensity_derivativeL1 b.positive _ _ h)
      _ _ (by linarith only [hw]) hx.1 hx.2 (RowDirection.ordinary_window k)
      t p.1 (primaryAngularSign k.2) 1 u v ht htT hp'.admissible.1.1 hp'.1.2 le_rfl hu hv
      _ (RowDirection.reset_bound hp' k.1) (primaryAngularSign_abs k.2)
      D.b D.smooth D.bound hdb hD.active s s hs hs hcard hcard (SignedSlot d) D.s
      D.g D.gs D.gb hdg D.partition
    change |ordinaryDiagonalCutoffClassicalDensityCountDifference C.cut C.nonneg C.fin ε
      b.root (b.bottom.trans_le ht) D.s D.column p.1 (replaceCoordinate k.1 p.2 0) k.1
      (primaryAngularSign k.2) D.b D.smooth D.bound 1 (frozenDensity _ _) (Icc _ _)| ≤ _ at h
    erw [ordinaryDiagonalCutoffClassicalDensityCountDifference_pi_inclusive_error
      false false C.cut C.nonneg C.fin ε b.root b.bottom ht D.s D.column
      (fun _ _ _ => Complex.conj_ofReal _) hp'.admissible.1.1 hp'.1.2 zero_lt_one b.small b.tiny
      _ (RowDirection.reset_bound hp' k.1) k.1 (primaryAngularSign_abs k.2)
      D.b D.smooth D.bound hD.active _ measurableSet_Icc (RowDirection.ordinary_window k),
      he,inv_one] at h
    have hout := abs_le_primaryRowCountCost hF (div_nonneg hA.le Real.pi_pos.le)
      ((abs_le_div_pi_of_pi_mul_bound h).trans_eq (by
        unfold F GridSource.mass; simp only [div_eq_mul_inv]; ac_rfl)) he'
    exact hi _ _ hout (le_max_left _ _)
  | none =>
    have hx := frozenDensity_endpoint h₀ (3/2)
    have h := hc d hd' C.Ω C.fin hp C.L C.nonneg C.f C.cut _ (frozenDensity_smooth _ _)
      (frozenDensity_compact h₀ (3/2)) (fun _ h => by
        rw [pow_zero,mul_one]; exact penaltyDensity_derivativeL1 _ h)
      _ _ (by norm_num) hx.1 hx.2 (RowDirection.central_subset (d:=d) (ε:=ε))
      t 1 u v ht htT le_rfl hu hv p.2 hp'.2 D.b D.smooth D.bound hdb hD.active
      s s hs hs hcard hcard (SignedSlot d) D.s D.g D.gs D.gb hdg D.partition
    change |centralDiagonalCutoffClassicalDensityCountDifference C.cut C.nonneg C.fin ε
      b.root (b.bottom.trans_le ht) D.s D.column p.2 D.b D.smooth D.bound 1
      (frozenDensity _ _) (Icc _ _)| ≤ _ at h
    erw [centralDiagonalCutoffClassicalDensityCountDifference_pi_inclusive_error false false
      C.cut C.nonneg C.fin ε (by omega) b.root b.bottom ht zero_lt_one D.s D.column
      (fun _ _ _ => Complex.conj_ofReal _) b.small p.2 hp'.2 D.b D.smooth D.bound hD.active
      _ measurableSet_Icc (RowDirection.central_subset (d:=d) (ε:=ε)),he,inv_one] at h
    have hout := abs_le_primaryRowCountCost hF (div_nonneg hB.le Real.pi_pos.le)
      ((abs_le_div_pi_of_pi_mul_bound h).trans_eq (by
        unfold F GridSource.mass; simp only [div_eq_mul_inv]; ac_rfl)) he'
    exact hi _ _ hout (le_max_right _ _)

end AngularRange
end HighDimensionalNeumannPolya
