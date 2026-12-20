module

public import HighDimensionalNeumannPolya.IntegratedDoubleCut

/-! A local averaging estimate with a common pair of column maps. The
second cost multiplies only the linked Hilbert--Schmidt mass. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff
namespace HighDimensionalNeumannPolya

variable {n : ℕ} {H K G J : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

def PairStripBudget (ρ : ParameterSpace (n+1) → ℝ)
    (A : ParameterSpace (n+1) → H →L[ℂ] H) (B : ParameterSpace (n+1) → G →L[ℂ] G)
    (κ h R S : ℝ) : Prop :=
  ∀ σ τ : ℝ, |σ| = 1 → |τ| = 1 → ∃ v Q, ‖v‖ = 1 ∧ IsOpen Q ∧ Convex ℝ Q ∧
    tsupport (fun x => (ρ x : ℂ)) ⊆ Q ∧ SignedStripOn A v Q σ κ h ∧ SignedStripOn B v Q τ κ h ∧
    parameterDirectionalDensityCost volume (fun x => (ρ x : ℂ)) v κ h 1 ≤ R ∧
    parameterDirectionalDensityCost volume (fun x => (ρ x : ℂ)) v κ h 2 ≤ S

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]
  [FiniteDimensional ℂ G] [FiniteDimensional ℂ J]

theorem PairStripBudget.cap_bound
    {ρ : ParameterSpace (n+1) → ℝ} {A : ParameterSpace (n+1) → H →L[ℂ] H}
    {B : ParameterSpace (n+1) → G →L[ℂ] G} {κ h R S : ℝ}
    (hb : PairStripBudget ρ A B κ h R S)
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hp : ∀ p, 0 ≤ ρ p)
    (hm : Measurable A) (hA : ∀ p, IsSelfAdjoint (A p)) (C : K →L[ℂ] H)
    (hn : Measurable B) (hB : ∀ p, IsSelfAdjoint (B p)) (D : J →L[ℂ] G)
    {U : J →L[ℂ] K} (hu : ‖U‖ ≤ 1)
    (hκ : 0 < κ) (hh : 0 < h) (hh1 : h ≤ 1) {T : ℝ} (hT : 0 < T) :
    (∫ p, ρ p * capNorm ((compressedResolvent (A p) C).comp
      (U.comp (compressedResolvent (B p) D)))) ≤
      8 * T⁻¹ * (singleStripConstant * R * (hilbertSchmidtNorm C ^ 2 + hilbertSchmidtNorm D ^ 2)) +
      64 * T ^ 4 * (pairStripConstant * S * hilbertSchmidtNorm (columnInteraction C U D) ^ 2) := by
  have hi := hρ.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  refine integrated_double_cut volume hi hp (measurable_compressedResolvent hm C)
    (measurable_compressedResolvent hn D) (fun p => compressedResolvent_selfAdjoint (hA p) C)
    (fun p => compressedResolvent_selfAdjoint (hB p) D) hu ?_ ?_ hT
  · intro a ha
    have hi₁ := integrable_stripTrace volume hm hA C hi ha.le
    have hi₂ := integrable_stripTrace volume hn hB D hi ha.le
    have he := local_stripTrace_bound hρ hc hp hm hA C ha.le hκ hh hh1 (R := R)
      (fun σ hσ => by
        obtain ⟨v,Q,hv,ho,hq,hs,hl,_,hr,_⟩ := hb σ 1 hσ (by norm_num)
        exact ⟨v,Q,hv,ho,hq,hs,hl,hr⟩)
    have hf := local_stripTrace_bound hρ hc hp hn hB D ha.le hκ hh hh1 (R := R)
      (fun τ hτ => by
        obtain ⟨v,Q,hv,ho,hq,hs,_,hl,hr,_⟩ := hb 1 τ (by norm_num) hτ
        exact ⟨v,Q,hv,ho,hq,hs,hl,hr⟩)
    simp only [mul_add]
    refine ⟨hi₁.add hi₂, ?_⟩
    rw [integral_add hi₁ hi₂]
    exact (add_le_add he hf).trans_eq (by ring)
  · intro a ha
    refine ⟨integrable_stripPair volume hm hA C hn hB D U hi ha.le, ?_⟩
    have he := local_stripPair_bound hρ hc hp hm hA C hn hB D U ha.le hκ hh hh1 (R := S)
      (fun σ τ hσ hτ => by
        obtain ⟨v,Q,hv,ho,hq,hs,hl,hr,_,hc'⟩ := hb σ τ hσ hτ
        exact ⟨v,Q,hv,ho,hq,hs,hl,hr,hc'⟩)
    exact he.trans_eq (by ring)

end HighDimensionalNeumannPolya
