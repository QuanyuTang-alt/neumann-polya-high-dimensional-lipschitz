module

public import HighDimensionalNeumannPolya.CutoffRelativeIndex

/-! The leading count for every admissible spatial cutoff.
The constant is uniform in dimension and domain. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open NeumannProduct (Similarity)
open Filter
variable {Ω Ω' : Opens (Point d)} {L L' α α' t p : ℝ} {f g : Point d → ℝ}

theorem angular_cutoff_range : AngularRange ((1:ℝ≥0)/10000) 1 1 1 := by
  constructor <;> norm_num

theorem cutoff_bulk_bound (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∃ D : ℕ, ∀ X : NormalizedDomain, D ≤ X.d →
      ∀ (f : Point X.d → ℝ) (hf : SpatialCutoffAdmissible X.Ω.domain L X.alpha f)
        (n : ℕ), wholeSpaceCutoffIndex hf hL X.p ≤ n → X.W - K*X.B ≤ n := by
  have b := angular_cutoff_range
  obtain ⟨K,hK,hk⟩ := b.total_cutoff
  have hG := b.net hL (by norm_num : (0:ℝ)<1)
  obtain ⟨D,hD⟩ := eventually_atTop.1 ((hk.and hG).and (eventually_ge_atTop 16))
  have hx := cutoffTraceSpatialWeight_nonneg hL
  refine ⟨(cutoffTraceSpatialWeight L + 1)*K + 1,by positivity,D,?_⟩
  intro X hd f hf n hn
  obtain ⟨⟨ha,hg⟩,hd'⟩ := hD X.d hd
  let C : GridSource X.d := ⟨X.Ω.domain,X.Ω.volume_lt_top,L,hL,f,by rwa [← X.alpha_eq]⟩
  obtain ⟨G,hi,hj,hl⟩ := hg C rfl X.Ω.volume_pos X.unity_surface
  have hm : C.mass = X.B := X.B_eq.symm
  rw [hm,one_mul] at hj
  have hp : 8 ≤ (X.d:ℝ)/2 := by
    have : 16 ≤ (X.d:ℝ) := by exact_mod_cast hd'
    linarith
  have hh : ∀ U, X.W - (n:ℝ) - (cutoffTraceSpatialWeight L + 1)*K*X.B ≤ G U := by
    intro U
    have h₁ := ha (C.rotate U) (C.rotate_pos X.Ω.volume_pos U) 1 le_rfl le_rfl
    have h₂ := hl U 1 le_rfl le_rfl 1 (by norm_num) (by norm_num)
    have h₃ := (C.rotate U).relative_le X.dim_pos hp b.positive
      (by apply le_trans _ hp; norm_num) b.root b.bottom le_rfl ((C.rotate_index_le U).trans hn)
    have he : domainVolume ((C.rotate U).Ω : Set (Point X.d)) = X.Ω.vol :=
      orthogonalDomain_domainVolume (frameIsometry U).symm X.Ω.domain
    rw [he,← show X.W = weyl X.d X.Ω.vol ((X.d:ℝ)/2) from X.Ω.W_eq_weyl X.p_pos] at h₃
    dsimp only at h₁
    rw [C.rotate_mass,hm,show (C.rotate U).L = L from rfl] at h₁
    linarith only [(abs_le.mp h₁).1,h₂,h₃]
  have h := (integral_mono (integrable_const _) hi hh).trans hj
  simp only [integral_const,probReal_univ,one_smul] at h
  linarith only [h]

end HighDimensionalNeumannPolya
