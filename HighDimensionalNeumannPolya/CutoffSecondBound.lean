module

public import HighDimensionalNeumannPolya.CutoffBulkBound
public import HighDimensionalNeumannPolya.CutoffDisjoint

/-! A second, disjoint test can use at most a constant times the
relative heat mass in the low-excess regime. -/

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

theorem cutoff_second_bound (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∃ D : ℕ, ∀ X : NormalizedDomain, D ≤ X.d → X.excess ≤ 1 →
      ∀ (f g : Point X.d → ℝ), SpatialCutoffAdmissible X.Ω.domain L X.alpha f →
      SeparatedCutoffs f g → ∀ {L' α' : ℝ} (hg : SpatialCutoffAdmissible X.Ω.domain L' α' g)
        (hL' : 0 ≤ L'), wholeSpaceCutoffIndex hg hL' X.p ≤ (⌊K*X.B⌋₊ : ℕ∞) := by
  obtain ⟨K,hK,D,hD⟩ := cutoff_bulk_bound hL
  refine ⟨K+1,by positivity,D,?_⟩
  intro X hd hx f g hf hs L' α' hg hL'
  apply sSup_le
  rintro _ ⟨T,hfin,rfl,hT⟩
  have hn := (X.Ω.N_eq_formIndex X.dim_pos X.p_pos).symm.le
  obtain ⟨hi,hr⟩ := hs.sub_index hf hL hg hL' hn T hT
  have ha := hD X hd f hf _ hi
  rw [Nat.cast_sub hr] at ha
  rw [NormalizedDomain.excess,div_le_iff₀ X.B_pos,NormalizedDomain.N] at hx
  apply ENat.natCast_le_natCast.mpr
  apply Nat.le_floor
  linarith only [ha,hx]

end HighDimensionalNeumannPolya
