module

public import HighDimensionalNeumannPolya.DiluteTrace
public import HighDimensionalNeumannPolya.DiluteSchmidt
public import HighDimensionalNeumannPolya.CutoffSecondBound
public import HighDimensionalNeumannPolya.TraceIndexSchmidt

/-! Constants and relative masses for the disjoint tests. The
comparison uses the bulk estimate only on the first cutoff. -/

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

def surface := surfaceVolume X.Ω.domain X.Ω.volume_lt_top

theorem surface_pos : 0 < X.surface := X.unity_surface

theorem surface_eq : X.surface = X.Ω.vol * X.alpha := by
  rw [surface,surfaceVolume_eq _ _ X.Ω.volume_pos,X.alpha_eq]
  rfl

theorem B_surface : X.B = unitWeyl X.d * X.surface := by
  rw [surface_eq,B,X.W_eq,unitWeyl,p]
  ring

def RegionPair (S : Opens (Point X.d)) (L a M : ℝ) : Prop :=
  ∃ f g : Point X.d → ℝ, SpatialCutoffAdmissible X.Ω.domain L X.alpha f ∧
    SpatialCutoffAdmissible X.Ω.domain L 1 g ∧ SeparatedCutoffs f g ∧
    Supported X.Ω.domain S g ∧ a*X.surface ≤ spaceMass X.Ω.domain g ∧
    derivativeMass X.Ω.domain g ≤ M*X.surface

theorem dilute_trace_lower (hd : 2*D < X.p) (hD : 1 ≤ D)
    (hL : 0 ≤ L) (hg : SpatialCutoffAdmissible X.Ω.domain L 1 g)
    (hM : derivativeMass X.Ω.domain g ≤ M*X.surface)
    (ha : a*X.surface ≤ spaceMass X.Ω.domain g) (he : M + 1 ≤ D*a) :
    diluteFraction D * X.B ≤ (operatorTrace (doubled D hg hL)).re := by
  have hr := X.surface_pos
  have hs : X.surface ≤ D*spaceMass X.Ω.domain g - derivativeMass X.Ω.domain g := by
    linarith only [hM,mul_le_mul_of_nonneg_right he hr.le,
      mul_le_mul_of_nonneg_left ha (zero_le_one.trans hD)]
  refine le_trans ?_ (doubled_lower hg hL X.Ω.volume_lt_top (zero_le_one.trans hD))
  rw [B_surface,← mul_assoc]
  apply mul_le_mul _ hs hr.le (by positivity)
  refine (diluteBand_lower X.dim_pos hD hd).trans ?_
  linarith only [measureReal_nonneg (μ:=volume) (s:=diluteBand X.d D)]

theorem dilute_heat_le (hd : 2*D < X.p) (hD : 1 ≤ D)
    (hL : 0 ≤ L) (hg : SpatialCutoffAdmissible X.Ω.domain L 1 g)
    (hM : derivativeMass X.Ω.domain g ≤ M*X.surface)
    (ha : a*X.surface ≤ spaceMass X.Ω.domain g) (he : M + 1 ≤ D*a)
    (hS : volume (S : Set (Point X.d)) < ∞) (hs : Supported X.Ω.domain S g)
    (hn : wholeSpaceCutoffIndex hg hL X.p ≤ (⌊K*X.B⌋₊ : ℕ∞)) (hK : 0 < K) :
    diluteFraction D ^ 2 * X.surface ≤
      (K * heatCost D L) * heatPairing (1/8) (domainIndicator S hS) := by
  have hl := X.dilute_trace_lower hd hD hL hg hM ha he
  have hp := mul_pos (diluteFraction_pos D) X.B_pos
  have h₀ := zero_le_one.trans hD
  have hc := (doubled_trace hg hL X.Ω.volume_lt_top h₀).1
  have hi := (doubled_index D hg hL X.Ω.volume_lt_top h₀).trans hn
  obtain ⟨hh,hb⟩ := doubled_hs hg hL X.dim_pos X.Ω.volume_lt_top hD hS hs
  have ht := trace_sq_le_index_mul_hs hc hh (doubled_self D hg hL) hi (hp.le.trans hl)
  have hx := ((pow_le_pow_left₀ hp.le hl 2).trans ht).trans
    (mul_le_mul (Nat.floor_le (mul_pos hK X.B_pos).le) hb (sq_nonneg _) (mul_pos hK X.B_pos).le)
  apply (mul_le_mul_iff_right₀ (mul_pos X.B_pos (unitWeyl_pos X.dim_pos))).mp
  rw [B_surface] at hx ⊢
  unfold heatSize at hx
  linarith only [hx]

theorem uniform_region_heat (hL : 0 ≤ L) (ha : 0 < a) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n : ℕ, ∀ Y : NormalizedDomain, n ≤ Y.d → Y.excess ≤ 1 →
    ∀ (S : Opens (Point Y.d)) (hs : volume (S : Set (Point Y.d)) < ∞),
      Y.RegionPair S L a M → δ * Y.surface ≤ heatPairing (1/8) (domainIndicator S hs) := by
  let D := max 1 ((M+1)/a)
  have hD : 1 ≤ D := le_max_left _ _
  have he : M+1 ≤ D*a := (div_le_iff₀ ha).mp (le_max_right _ _)
  obtain ⟨K,hK,m,hm⟩ := cutoff_second_bound hL
  have hc := mul_pos hK (heatCost_pos D hL)
  obtain ⟨r,hr⟩ := exists_nat_gt (4*D)
  refine ⟨diluteFraction D ^ 2 / (K * heatCost D L),
    div_pos (sq_pos_of_pos (diluteFraction_pos D)) hc,max m r,?_⟩
  rintro Y hy hx S hs ⟨f,g,hf,hg,hsep,hsup,hvol,hder⟩
  have hd : 2*D < Y.p := by
    have : (r:ℝ) ≤ Y.d := by exact_mod_cast (le_max_right _ _).trans hy
    rw [p]
    linarith
  have hn := hm Y ((le_max_left _ _).trans hy) hx f g hf hsep hg hL
  rw [div_mul_eq_mul_div,div_le_iff₀ hc,mul_comm _ (K * heatCost D L)]
  exact Y.dilute_heat_le hd hD hL hg hder hvol he hs hsup hn hK

end NormalizedDomain
end HighDimensionalNeumannPolya
