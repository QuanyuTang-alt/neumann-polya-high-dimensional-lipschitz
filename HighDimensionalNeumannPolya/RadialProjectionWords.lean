module

public import HighDimensionalNeumannPolya.CompactRadialWeights
public import HighDimensionalNeumannPolya.SymbolProjectionWords
public import Mathlib.Analysis.Calculus.Deriv.Support

/-!
Arbitrary smooth compactly supported radial profiles, not just powers
of the three numerator weights. Compact support supplies all scalar
bounds, and the word budgets are independent of the actual dimension.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

structure CompactRadialProfile where
  profile : ℝ → ℝ
  smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) profile
  compact : HasCompactSupport profile

namespace CompactRadialProfile

def radius (u : CompactRadialProfile) : ℝ≥0 :=
  ⟨u.compact.exists_pos_le_norm.choose, u.compact.exists_pos_le_norm.choose_spec.1.le⟩

theorem zero_below (u : CompactRadialProfile) (x : ℝ) (hx : x < -(u.radius : ℝ)) :
    u.profile x = 0 := by
  apply u.compact.exists_pos_le_norm.choose_spec.2
  change (u.radius : ℝ) ≤ ‖x‖
  rw [Real.norm_eq_abs]
  exact le_trans (by linarith only [hx]) (neg_le_abs x)

def bound (u : CompactRadialProfile) : ℝ≥0 :=
  ⟨max (u.smooth.continuous.bounded_above_of_compact_support u.compact).choose 0,
    le_max_right _ _⟩

theorem abs_le_bound (u : CompactRadialProfile) (x : ℝ) :
    |u.profile x| ≤ u.bound := by
  have h := (u.smooth.continuous.bounded_above_of_compact_support u.compact).choose_spec x
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

def derivativeBound (u : CompactRadialProfile) : ℝ≥0 :=
  ⟨max ((u.smooth.continuous_deriv (by norm_num)).bounded_above_of_compact_support
    u.compact.deriv).choose 0, le_max_right _ _⟩

theorem abs_deriv_le_bound (u : CompactRadialProfile) (x : ℝ) :
    |deriv u.profile x| ≤ u.derivativeBound := by
  have h :=
    ((u.smooth.continuous_deriv (by norm_num)).bounded_above_of_compact_support
      u.compact.deriv).choose_spec x
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

variable {d : ℕ}

def symbol (u : CompactRadialProfile) (v : ℝ) : BoundedSymbol (Point d) :=
  radialWeightSymbol u.profile u.smooth.continuous.measurable u.bound u.abs_le_bound v

def commutatorBound (u : CompactRadialProfile) (T : ℝ) : ℝ≥0 :=
  ⟨Real.sqrt (radialCommutatorHeatConstant u.bound u.derivativeBound T), Real.sqrt_nonneg _⟩

def letter (u : CompactRadialProfile) (T v : ℝ) : ProjectionLetter (FreeL2 d) :=
  symbolProjectionLetter (u.symbol v) (u.commutatorBound T)

theorem symbol_supported (u : CompactRadialProfile) {v t : ℝ} (hvt : v + u.radius ≤ t) :
    ∀ ξ : Point d, shellX d t ξ < 0 → (u.symbol v).symbol ξ = 0 :=
  radialWeightSymbol_supported u.smooth.continuous.measurable u.bound u.abs_le_bound
    u.zero_below hvt

theorem letter_controlled (u : CompactRadialProfile) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {v t T : ℝ} (hvt : v + u.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2) :
    ProjectionLetterControlled (positionProjection Ω) (relativeHeatMass Ω hfinite)
      (u.letter T v) := by
  apply symbolProjectionLetter_controlled Ω (relativeHeatMass_nonneg Ω hfinite hpos hd)
  have h := radialWeightSymbol_commutator_heat_le Ω hfinite hpos hd
    (u.smooth.of_le (by norm_num)) u.bound u.derivativeBound
    u.abs_le_bound u.abs_deriv_le_bound u.zero_below hvt ht htT hp
  change hilbertSchmidtSq (positionCommutator Ω (radialWeightSymbol u.profile
    u.smooth.continuous.measurable u.bound u.abs_le_bound v)) ≤ ENNReal.ofReal
      (Real.sqrt (radialCommutatorHeatConstant u.bound u.derivativeBound T) ^ 2 *
        relativeHeatMass Ω hfinite)
  rw [Real.sq_sqrt (radialCommutatorHeatConstant_nonneg u.bound u.derivativeBound T)]
  exact h

end CompactRadialProfile

def radialProductBudget : List CompactRadialProfile → ℝ
  | [] => 1
  | u :: us => (u.bound : ℝ) * radialProductBudget us

def radialCommutatorBudget (T : ℝ) : List CompactRadialProfile → ℝ
  | [] => 0
  | u :: us => (u.bound : ℝ) * radialCommutatorBudget T us +
      (u.commutatorBound T : ℝ) * radialProductBudget us

def radialTraceBudget (T : ℝ) : List CompactRadialProfile → ℝ
  | [] => 0
  | u :: us => (u.bound : ℝ) * radialTraceBudget T us +
      (u.commutatorBound T : ℝ) * radialCommutatorBudget T us

variable {d : ℕ}

theorem radialProjectionWord_budgets (T v : ℝ) (us : List CompactRadialProfile) :
    projectionProductBudget (us.map (fun u => u.letter (d := d) T v)) = radialProductBudget us ∧
      projectionCommutatorBudget (us.map (fun u => u.letter (d := d) T v)) =
        radialCommutatorBudget T us ∧
      projectionTraceBudget (us.map (fun u => u.letter (d := d) T v)) = radialTraceBudget T us := by
  induction us with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons u us ih =>
    simp only [List.map_cons, projectionProductBudget, projectionCommutatorBudget,
      projectionTraceBudget, radialProductBudget, radialCommutatorBudget, radialTraceBudget,
      ih.1, ih.2.1, ih.2.2]
    exact ⟨rfl, rfl, rfl⟩

theorem radialProjectionWord_freeProduct (v T : ℝ) (us : List CompactRadialProfile) :
    projectionFreeProduct (us.map (fun u => u.letter (d := d) T v)) =
      (boundedSymbolProduct (us.map (fun u => u.symbol v))).operator volume := by
  induction us with
  | nil => exact (boundedSymbolOne_operator volume).symm
  | cons u us ih =>
    simp only [List.map_cons, projectionFreeProduct, boundedSymbolProduct, boundedSymbolMul_operator]
    change (u.symbol v).operator volume *
      projectionFreeProduct (us.map (fun u => u.letter T v)) =
        (u.symbol v).operator volume * (boundedSymbolProduct (us.map (fun u => u.symbol v))).operator volume
    rw [ih]

theorem uniform_radialProjectionWords {T : ℝ} (_hT : 0 ≤ T) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ v : ℝ, ∀ us : List CompactRadialProfile, us ≠ [] →
          (∀ u ∈ us, v + u.radius ≤ t) →
            let letters := us.map (fun u => u.letter (d := d) T v)
            let Y := projectionWord (positionProjection Ω) letters
            let U := projectionFreeProduct letters
            IsTraceClass Y ∧
              ‖operatorTrace Y - (domainVolume (Ω : Set (Point d)) : ℂ) *
                ∫ ξ : Point d, (us.map (fun u => (u.symbol v).symbol ξ)).prod‖ ≤
                  radialTraceBudget T us * relativeHeatMass Ω hfinite ∧
              IsHilbertSchmidt (Y - U * positionProjection Ω) ∧
                IsHilbertSchmidt (Y - positionProjection Ω * U) ∧
                  hilbertSchmidtNorm (Y - U * positionProjection Ω) +
                    hilbertSchmidtNorm (Y - positionProjection Ω * U) ≤
                      4 * radialCommutatorBudget T us * Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨D₀, hD₀⟩ := exists_nat_ge (4 * T)
  refine ⟨max D₀ 4, ?_⟩
  intro d hd Ω hfinite hpos t ht htT v us hne hs
  dsimp only
  have hd4 : 4 ≤ d := (le_max_right D₀ 4).trans hd
  have hDd : (D₀ : ℝ) ≤ d := by exact_mod_cast (le_max_left D₀ 4).trans hd
  have hp : 2 * |t| ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    linarith only [hD₀, hDd, htT]
  let letters := us.map (fun u => u.letter (d := d) T v)
  let symbols := us.map (fun u => u.symbol (d := d) v)
  have hc : ∀ u ∈ letters, ProjectionLetterControlled (positionProjection Ω)
      (relativeHeatMass Ω hfinite) u := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
    exact z.letter_controlled Ω hfinite hpos hd4 (hs z hz) ht htT hp
  have hsupport : ∀ m ∈ symbols, ∀ ξ : Point d,
      (frozenFrequencyRadius 0 ((d : ℝ) / 2) t : ℝ) < ‖ξ‖ → m.symbol ξ = 0 := by
    intro m hm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    intro ξ hξ
    apply u.symbol_supported (hs u hu)
    rw [← frozenXSymbol_zero_eq_shellX]
    exact frozenXSymbol_neg_outside 0 ((d : ℝ) / 2) t ξ hξ
  have hsymbols : symbols ≠ [] := by
    intro hnil
    exact hne (List.eq_nil_of_map_eq_nil hnil)
  have hfree := boundedSymbolProduct_position_trace Ω hfinite
    (frozenFrequencyRadius 0 ((d : ℝ) / 2) t) symbols hsymbols hsupport
  have he : projectionFreeProduct letters = (boundedSymbolProduct symbols).operator volume :=
    radialProjectionWord_freeProduct v T us
  have hfreeClass : IsTraceClass (positionProjection Ω * projectionFreeProduct letters *
      positionProjection Ω) := by rw [he]; exact hfree.1
  have htrace := projectionWord_relativeTrace (positionProjection Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω)
      (relativeHeatMass_nonneg Ω hfinite hpos hd4) letters hc hfreeClass
  have hred := projectionWord_reduction (positionProjection Ω) (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd4) letters hc
  have hb := radialProjectionWord_budgets (d := d) T v us
  have hbTrace : projectionTraceBudget letters = radialTraceBudget T us := hb.2.2
  have hbComm : projectionCommutatorBudget letters = radialCommutatorBudget T us := hb.2.1
  rw [hbTrace] at htrace
  rw [hbComm] at hred
  refine ⟨htrace.1, ?_, hred.1, hred.2.1, ?_⟩
  · simpa only [he, hfree.2, symbols, List.map_map, Function.comp_def] using htrace.2
  · exact hred.2.2

end HighDimensionalNeumannPolya
