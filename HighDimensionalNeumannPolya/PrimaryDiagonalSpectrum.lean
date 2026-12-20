module

public import HighDimensionalNeumannPolya.SourceSupportedDiagonalSpectrum
public import HighDimensionalNeumannPolya.PrimaryRowSourceEndpoints

/-!
The actual primary rows have whole-sum weighted resolvent bounds.
All row geometry is discharged from their literal labels. For both
original numerators, the radial source condition is proved rather
than imposed on the raw angular weights.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

set_option maxHeartbeats 1000000

def primaryAngularSign (b : Bool) : ℝ := if b then 1 else -1

theorem primaryAngularSign_abs (b : Bool) : |primaryAngularSign b| = 1 := by
  cases b <;> norm_num [primaryAngularSign]

theorem signedPrimaryCoordinate_sign_mul (q : PrimaryAngularStep d) (y : Point d) :
    signedPrimaryCoordinate q y = primaryAngularSign q.2 * y q.1 := by
  cases h : q.2 <;> simp [signedPrimaryCoordinate, primaryAngularSign, h]

theorem primaryCompleteOutputWeightSymbol_ordinary_support
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length)
    (q : PrimaryAngularStep d)
    (hq : primaryRowLabel (primarySignedSteps (List.finRange d)) i = some q)
    (ξ : Point d)
    (hξ : (primaryOutputWeightSymbol (primarySignedSteps (List.finRange d)) i).symbol ξ ≠ 0) :
    1 / 25 ≤ primaryAngularSign q.2 * physicalMomentum ξ q.1 := by
  have hy : primaryOutputWeight (primarySignedSteps (List.finRange d)) i
      (physicalMomentum ξ) ≠ 0 := by
    simpa only [primaryOutputWeightSymbol, ne_eq, Complex.ofReal_eq_zero] using hξ
  simpa only [signedPrimaryCoordinate_sign_mul] using primaryCompleteOutputWeight_active i q hq _ hy

theorem primaryCompleteOutputWeightSymbol_central_support
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length)
    (hi : primaryRowLabel (primarySignedSteps (List.finRange d)) i = none)
    (ξ : Point d)
    (hξ : (primaryOutputWeightSymbol (primarySignedSteps (List.finRange d)) i).symbol ξ ≠ 0)
    (j : Fin d) : |physicalMomentum ξ j| ≤ 1 / 5 := by
  have hb : PhysicalBandSupported Finset.univ
      (primaryOutputWeight (primarySignedSteps (List.finRange d)) i) := by
    simpa only [primaryCompleteRowBand, hi] using primaryCompleteOutputWeight_band i
  have hy : primaryOutputWeight (primarySignedSteps (List.finRange d)) i
      (physicalMomentum ξ) ≠ 0 := by
    simpa only [primaryOutputWeightSymbol, ne_eq, Complex.ofReal_eq_zero] using hξ
  have hmem : physicalMomentum ξ ∈ coordinateBand Finset.univ (1 / 5) := by
    by_contra hn
    exact hy (hb _ hn)
  exact hmem j (Finset.mem_univ j)

def primaryDiagonalAnalyticFamily
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (ε : ℝ≥0)
    (t l : ℝ) (r : Point d)
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length) (z : ℂ) :
    TraceOperator (FreeL2 d) (FreeL2 d) :=
  match primaryRowLabel (primarySignedSteps (List.finRange d)) i with
  | none => centralDiagonalAnalyticFamily Z
      (primaryRowColumns (primarySignedSteps (List.finRange d)).length i)
      (fun n => primaryEntrySymbol (primarySignedSteps (List.finRange d)) i n) ε t r
      (primaryOutputWeightSymbol (primarySignedSteps (List.finRange d)) i) z
  | some q => ordinaryDiagonalAnalyticFamily Z
      (primaryRowColumns (primarySignedSteps (List.finRange d)).length i)
      (fun n => primaryEntrySymbol (primarySignedSteps (List.finRange d)) i n) ε t l r q.1
      (primaryAngularSign q.2) (primaryOutputWeightSymbol (primarySignedSteps (List.finRange d)) i) z

theorem primaryDiagonalAnalyticFamily_ordinary_resolvent
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (ε : ℝ≥0) {a δ t l x u Λ : ℝ} (ha : 0 < a)
    (hsource : (radialSourceMaskSymbol ε a t).operator volume * Z.operator = Z.operator)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ j : Fin d, |r j| ≤ ε * decayWeight j.val)
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length)
    (q : PrimaryAngularStep d)
    (hq : primaryRowLabel (primarySignedSteps (List.finRange d)) i = some q)
    (hx : |x| ≤ ε * decayWeight q.1.val) (hu : 0 < u) (huε : u ≤ ε * decayWeight q.1.val) :
    let A := (Λ⁻¹ : ℂ) • (primaryDiagonalAnalyticFamily Z ε t l r i
      ((x : ℂ) + Complex.I * u)).operator
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    IsUnit (1 - A) ∧ ‖Ring.inverse F * relativeResolvent A * Ring.inverse F‖ ≤
      (t + 3) ^ 2 / (3 / 50 * δ * u) := by
  dsimp only [primaryDiagonalAnalyticFamily]
  rw [hq]
  exact ordinaryDiagonalAnalyticFamily_sourceSupported_resolvent Z hZ _ _
    (fun _ _ _ => Complex.conj_ofReal _) ε ha hsource hδ hδt hl hl2 hε hεδ r hr q.1
    (primaryAngularSign_abs q.2) hx hu huε _
    (fun _ => Complex.conj_ofReal _) (primaryCompleteOutputWeightSymbol_ordinary_support i q hq)

theorem primaryDiagonalAnalyticFamily_central_resolvent
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (ε : ℝ≥0) (hd : 0 < d) {a δ t l x u Λ : ℝ} (ha : 0 < a)
    (hsource : (radialSourceMaskSymbol ε a t).operator volume * Z.operator = Z.operator)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hx : 0 ≤ x) (hx2 : x ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ j : Fin d, |r j| ≤ ε * decayWeight j.val)
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length)
    (hi : primaryRowLabel (primarySignedSteps (List.finRange d)) i = none) :
    let A := (Λ⁻¹ : ℂ) • (primaryDiagonalAnalyticFamily Z ε t l r i
      ((x : ℂ) + Complex.I * u)).operator
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    IsUnit (1 - A) ∧ ‖Ring.inverse F * relativeResolvent A * Ring.inverse F‖ ≤
      (t + 3) ^ 2 / u := by
  dsimp only [primaryDiagonalAnalyticFamily]
  rw [hi]
  exact centralDiagonalAnalyticFamily_sourceSupported_resolvent Z hZ _ _
    (fun _ _ _ => Complex.conj_ofReal _) ε hd ha hsource hδ hδt hx hx2 hε hu hu2 r hr _
    (fun _ => Complex.conj_ofReal _) (primaryCompleteOutputWeightSymbol_central_support i hi)

theorem originalPrimaryDiagonalAnalyticFamily_ordinary_resolvent
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l x u Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ j : Fin d, |r j| ≤ ε * decayWeight j.val)
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length) (q : PrimaryAngularStep d)
    (hq : primaryRowLabel (primarySignedSteps (List.finRange d)) i = some q)
    (hx : |x| ≤ ε * decayWeight q.1.val) (hu : 0 < u) (huε : u ≤ ε * decayWeight q.1.val) :
    let A := (Λ⁻¹ : ℂ) • (primaryDiagonalAnalyticFamily
      (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
        ε t l r i ((x : ℂ) + Complex.I * u)).operator
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    IsUnit (1 - A) ∧ ‖Ring.inverse F * relativeResolvent A * Ring.inverse F‖ ≤
      (t + 3) ^ 2 / (3 / 50 * δ * u) :=
  primaryDiagonalAnalyticFamily_ordinary_resolvent
    (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
    (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt)) ε ha
    (radialSourceMaskSymbol_mul_originalNumerator Ω ε ha (hδ.trans_le hδt))
    hδ hδt hl hl2 hε hεδ r hr i q hq hx hu huε

theorem cutoffPrimaryDiagonalAnalyticFamily_ordinary_resolvent
    {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l x u Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ j : Fin d, |r j| ≤ ε * decayWeight j.val)
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length) (q : PrimaryAngularStep d)
    (hq : primaryRowLabel (primarySignedSteps (List.finRange d)) i = some q)
    (hx : |x| ≤ ε * decayWeight q.1.val) (hu : 0 < u) (huε : u ≤ ε * decayWeight q.1.val) :
    let A := (Λ⁻¹ : ℂ) • (primaryDiagonalAnalyticFamily
      (originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt))
        ε t l r i ((x : ℂ) + Complex.I * u)).operator
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    IsUnit (1 - A) ∧ ‖Ring.inverse F * relativeResolvent A * Ring.inverse F‖ ≤
      (t + 3) ^ 2 / (3 / 50 * δ * u) :=
  primaryDiagonalAnalyticFamily_ordinary_resolvent
    (originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt))
    (originalCutoffNumerator_selfAdjoint hf hL ε ha (hδ.trans_le hδt)) ε ha
    (radialSourceMaskSymbol_mul_cutoffNumerator hf hL ε ha (hδ.trans_le hδt))
    hδ hδt hl hl2 hε hεδ r hr i q hq hx hu huε

theorem originalPrimaryDiagonalAnalyticFamily_central_resolvent
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (hd : 0 < d) {a δ t l x u Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hx : 0 ≤ x) (hx2 : x ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ j : Fin d, |r j| ≤ ε * decayWeight j.val)
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length)
    (hi : primaryRowLabel (primarySignedSteps (List.finRange d)) i = none) :
    let A := (Λ⁻¹ : ℂ) • (primaryDiagonalAnalyticFamily
      (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
        ε t l r i ((x : ℂ) + Complex.I * u)).operator
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    IsUnit (1 - A) ∧ ‖Ring.inverse F * relativeResolvent A * Ring.inverse F‖ ≤
      (t + 3) ^ 2 / u :=
  primaryDiagonalAnalyticFamily_central_resolvent
    (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
    (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt)) ε hd ha
    (radialSourceMaskSymbol_mul_originalNumerator Ω ε ha (hδ.trans_le hδt))
    hδ hδt hx hx2 hε hu hu2 r hr i hi

theorem cutoffPrimaryDiagonalAnalyticFamily_central_resolvent
    {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (hd : 0 < d) {a δ t l x u Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hx : 0 ≤ x) (hx2 : x ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ j : Fin d, |r j| ≤ ε * decayWeight j.val)
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length)
    (hi : primaryRowLabel (primarySignedSteps (List.finRange d)) i = none) :
    let A := (Λ⁻¹ : ℂ) • (primaryDiagonalAnalyticFamily
      (originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt))
        ε t l r i ((x : ℂ) + Complex.I * u)).operator
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    IsUnit (1 - A) ∧ ‖Ring.inverse F * relativeResolvent A * Ring.inverse F‖ ≤
      (t + 3) ^ 2 / u :=
  primaryDiagonalAnalyticFamily_central_resolvent
    (originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt))
    (originalCutoffNumerator_selfAdjoint hf hL ε ha (hδ.trans_le hδt)) ε hd ha
    (radialSourceMaskSymbol_mul_cutoffNumerator hf hL ε ha (hδ.trans_le hδt))
    hδ hδt hx hx2 hε hu hu2 r hr i hi

end HighDimensionalNeumannPolya
