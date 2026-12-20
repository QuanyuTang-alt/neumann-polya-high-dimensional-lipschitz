module

public import HighDimensionalNeumannPolya.SpatialCutoffMass

/-! Test on two separated level ranges of a smooth spatial profile.
The larger superlevel controls both the bulk defect and the
derivative cost, while the smaller one supplies positive mass. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
namespace NormalizedDomain
variable (X : NormalizedDomain)
open Dilute
variable {L a M D K : ℝ} {f g : Point X.d → ℝ} {S : Opens (Point X.d)}
open SpatialProfile
variable {C : ℝ≥0} (γ : SpatialProfile X.d C) {τ : ℝ}

def level (τ : ℝ) := γ.above X.Ω.domain τ

theorem level_fin (τ : ℝ) : volume (X.level γ τ : Set (Point X.d)) < ∞ :=
  γ.above_fin X.Ω.volume_lt_top _

def levelVol (τ : ℝ) := volume.real (X.level γ τ : Set (Point X.d))

def levelHeat (τ : ℝ) := heatPairing (1/8) (domainIndicator (X.level γ τ) (X.level_fin γ τ))

theorem upper_adm (hL : 1 ≤ L) (hg : (price C (2*τ) (3*τ):ℝ) ≤ L) :
    SpatialCutoffAdmissible X.Ω.domain L 1 (γ.cut (2*τ) (3*τ)) := by
  refine ⟨(intervalStep_smooth _ _).comp γ.smooth,fun _ => (intervalStep_mem _ _ _).1,
    fun _ => (intervalStep_mem _ _ _).2,fun x => (γ.cut_grad _ _ x).trans hg,?_⟩
  rw [mul_one]
  have hv : 0 ≤ X.Ω.vol := X.Ω.vol_pos.le
  exact (measureReal_mono inter_subset_left X.Ω.volume_lt_top.ne).trans
    (le_mul_of_one_le_left hv hL)

theorem lower_adm (hτ : 0 < τ) (hf : (price C (τ/2) τ:ℝ) ≤ L)
    (hv : X.levelVol γ (τ/2) ≤ M*X.surface) (hM : M ≤ L) :
    SpatialCutoffAdmissible X.Ω.domain L X.alpha (γ.reverseCut (τ/2) τ) := by
  refine ⟨contDiff_const.sub ((intervalStep_smooth _ _).comp γ.smooth),
    fun _ => sub_nonneg.mpr (intervalStep_mem _ _ _).2,
    fun _ => sub_le_self _ (intervalStep_mem _ _ _).1,
    fun x => (γ.reverse_grad _ _ x).trans hf,?_⟩
  have he : spatialCutoffDefect X.Ω.domain (γ.reverseCut (τ/2) τ) ⊆
      (X.level γ (τ/2) : Set (Point X.d)) := by
    intro x hx
    refine ⟨hx.1,show τ/2 < γ.val x from lt_of_not_ge fun h => hx.2 ?_⟩
    rw [reverseCut,(γ.cut_zero (half_lt_self hτ) h).1,sub_zero]
  refine (measureReal_mono he (X.level_fin γ _).ne).trans (hv.trans ?_)
  rw [mul_assoc,← show X.surface =
    domainVolume (X.Ω.domain : Set (Point X.d))*X.alpha from X.surface_eq]
  exact mul_le_mul_of_nonneg_right hM X.surface_pos.le

theorem level_pair (hτ : 0 < τ) (hL : 1 ≤ L) (hf : (price C (τ/2) τ:ℝ) ≤ L)
    (hg : (price C (2*τ) (3*τ):ℝ) ≤ L) (hM : M ≤ L)
    (hv : X.levelVol γ (τ/2) ≤ M*X.surface) (ha : a*X.surface ≤ X.levelVol γ (3*τ)) :
    X.RegionPair (X.level γ (τ/2)) L a (L^2*M) := by
  have hs : Supported X.Ω.domain (X.level γ (τ/2)) (γ.cut (2*τ) (3*τ)) := by
    intro x hx hy
    have h : γ.val x ≤ τ/2 := le_of_not_gt fun h => hy ⟨hx,h⟩
    exact γ.cut_zero (by linarith) (by linarith)
  have hh := X.upper_adm γ hL hg
  refine ⟨_,_,X.lower_adm γ hτ hf hv hM,hh,γ.separated hτ,hs,ha.trans ?_,?_⟩
  · apply spaceMass_lower hh X.Ω.volume_lt_top (γ.above_le _)
    exact fun _ hx => intervalStep_one (by linarith) hx.2.le
  · rw [mul_assoc]
    exact (derivativeMass_upper hh (X.level_fin γ _) hs).trans
      (mul_le_mul_of_nonneg_left hv (sq_nonneg _))

theorem uniform_level_heat (C : ℝ≥0) (hτ : 0 < τ) (ha : 0 < a) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n : ℕ, ∀ Y : NormalizedDomain, n ≤ Y.d → Y.excess ≤ 1 →
    ∀ ψ : SpatialProfile Y.d C, Y.levelVol ψ (τ/2) ≤ M*Y.surface →
      a*Y.surface ≤ Y.levelVol ψ (3*τ) → δ * Y.surface ≤ Y.levelHeat ψ (τ/2) := by
  let L := max (max 1 M) (max (price C (τ/2) τ:ℝ) (price C (2*τ) (3*τ):ℝ))
  have hL : 1 ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have hM : M ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have hf : (price C (τ/2) τ:ℝ) ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hg : (price C (2*τ) (3*τ):ℝ) ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨δ,hδ,n,hn⟩ := uniform_region_heat (zero_le_one.trans hL) ha (L^2*M)
  exact ⟨δ,hδ,n,fun Y hd hx ψ hv hm => hn Y hd hx _ (Y.level_fin ψ _)
    (Y.level_pair ψ hτ hL hf hg hM hv hm)⟩

end NormalizedDomain
end HighDimensionalNeumannPolya
