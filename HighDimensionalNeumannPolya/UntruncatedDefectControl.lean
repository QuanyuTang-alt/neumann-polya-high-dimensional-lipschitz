module

public import HighDimensionalNeumannPolya.ConvexDefectIncrement
public import HighDimensionalNeumannPolya.ConvexSplitTrace
public import HighDimensionalNeumannPolya.FrozenRadialBound

/-!
Removal of the radial cutoff for the literal numerator defect and free
commutator. All tail constants are chosen before the dimension, domain
and damping parameter. Identification uses exact eventual stationarity.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def fixedReference (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  let w := fixedProductWordSymbol ε a ha t l ht hl r hr
  threeWeightReference ((w fixedLowXRootPowers).operator volume)
    ((w fixedLowXXRootPowers).operator volume) ((w fixedLowXSquarePowers).operator volume)

theorem fixedLowXReference_eq_untruncated (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (hbound : frozenRadialUpperBound ε ((d : ℝ) / 2) t ≤ R) :
    fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr =
      fixedReference ε a ha t l (hδ.trans_le hδt) hl r hr := by
  simp only [fixedLowXReference, fixedReference,
    fixedProductLowXSymbol_eq_untruncated ε ha hδ hδt hl hR r hr hbound]

theorem fixedReference_selfAdjoint (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    IsSelfAdjoint (fixedReference ε a ha t l ht hl r hr) := by
  let R := max 0 (frozenRadialUpperBound ε ((d : ℝ) / 2) t)
  rw [← fixedLowXReference_eq_untruncated ε ha ht le_rfl hl (le_max_left _ _) r hr
    (le_max_right _ _) (R := R)]
  exact fixedLowXReference_selfAdjoint ε ha ht le_rfl hl (le_max_left _ _) r hr

set_option maxHeartbeats 800000 in
theorem uniform_fixedOperatorDefects_radial_tail (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
            ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 → ∀ R : ℝ, ∀ hR : 1 ≤ R,
              ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                  let P := positionProjection Ω
                  let A := fixedDampedNumerator Ω ε a ha t l (hδ.trans_le hδt) hl r hr τ hτ
                  let b := fixedReference ε a ha t l (hδ.trans_le hδt) hl r hr
                  let A_R := fixedLowXDampedNumerator Ω ε a ha δ t l R
                    hδ hδt hl (by linarith) r hr τ hτ
                  let b_R := fixedLowXReference ε a ha δ t l R hδ hδt hl (by linarith) r hr
                  (IsHilbertSchmidt ((A - b * P) - (A_R - b_R * P)) ∧
                    hilbertSchmidtNorm ((A - b * P) - (A_R - b_R * P)) ≤
                      C * Real.exp (-(fullWeightExponent ε / 16) * R) *
                        Real.sqrt (relativeHeatMass Ω hfinite)) ∧
                  (IsHilbertSchmidt ((b * P - P * b) - (b_R * P - P * b_R)) ∧
                    hilbertSchmidtNorm ((b * P - P * b) - (b_R * P - P * b_R)) ≤
                      D * Real.exp (-(fullWeightExponent ε / 16) * R) *
                        Real.sqrt (relativeHeatMass Ω hfinite)) := by
  obtain ⟨C, hC, hCdecay⟩ := cutoffExponential_convexVariation ε a ha δ T
  have hcomm : CutoffExponentialBound (fullWeightExponent ε / 16)
      (fun R => fixedProductMarkGain ε .highX (2 * (R - 1)) *
        convexDerivativeCommutatorConstant ε a ha δ T) := by
    have h := ((cutoffExponential_highXGain ε).const_mul
      (convexDerivativeCommutatorConstant ε a ha δ T)).mono
      (show fullWeightExponent ε / 16 ≤ fullWeightExponent ε / 4 by
        linarith only [fullWeightExponent_pos ε])
    simpa only [mul_comm] using h
  obtain ⟨D, hD, hDdecay⟩ := hcomm
  let η := fullWeightExponent ε / 16
  have hη : 0 < η := div_pos (fullWeightExponent_pos ε) (by norm_num)
  have hden : 0 < 1 - Real.exp (-η) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hη))
  obtain ⟨d₁, hd₁⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  refine ⟨C / (1 - Real.exp (-η)), D / (1 - Real.exp (-η)),
    div_nonneg hC hden.le, div_nonneg hD hden.le, max d₁ 4, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 R hR r hr τ hτ
  have hd4 : 4 ≤ d := (le_max_right d₁ 4).trans hd
  have hdd : (d₁ : ℝ) ≤ d := by exact_mod_cast (le_max_left d₁ 4).trans hd
  have ht : 0 < t := hδ.trans_le hδt
  have hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)]
    linarith only [hd₁, hdd, htT]
  have hp0 : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht.le]
    have hp' := hp
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp'
    linarith only [hp', sq_nonneg (ε : ℝ)]
  have hR0 : 0 ≤ R := by linarith
  let P := positionProjection Ω
  let A (X : ℝ) (hX : 0 ≤ X) :=
    fixedLowXDampedNumerator Ω ε a ha δ t l X hδ hδt hl hX r hr τ hτ
  let b (X : ℝ) (hX : 0 ≤ X) :=
    fixedLowXReference ε a ha δ t l X hδ hδt hl hX r hr
  let g (X : ℝ) := A (max X 0) (le_max_right _ _) - b (max X 0) (le_max_right _ _) * P
  let q (X : ℝ) := b (max X 0) (le_max_right _ _) * P - P * b (max X 0) (le_max_right _ _)
  have hg (X : ℝ) (hX : 0 ≤ X) : g X = A X hX - b X hX * P := by
    simp only [g, max_eq_left hX]
  have hq (X : ℝ) (hX : 0 ≤ X) : q X = b X hX * P - P * b X hX := by
    simp only [q, max_eq_left hX]
  have hstep (k : ℕ) :
      IsHilbertSchmidt (g (expandingDyadicRadius R (k + 1)) - g (expandingDyadicRadius R k)) ∧
        hilbertSchmidtNorm (g (expandingDyadicRadius R (k + 1)) - g (expandingDyadicRadius R k)) ≤
          C * Real.exp (-η * expandingDyadicRadius R k) * Real.sqrt (relativeHeatMass Ω hfinite) := by
    have hk := expandingDyadicRadius_ge hR0 k
    have hk0 := hR0.trans hk
    have hs0 := hR0.trans (expandingDyadicRadius_ge hR0 (k + 1))
    rw [hg _ hs0, hg _ hk0]
    have h := fixedLowXDefect_increment Ω hfinite hpos hd4 ε ha hδ hδt htT
      hl hl2 (hR.trans hk) hp r hr τ hτ
    refine ⟨by simpa only [A, b, P, expandingDyadicRadius_succ] using h.1, ?_⟩
    have hn := h.2.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (hCdecay _ hk0)) (Real.sqrt_nonneg _))
    simpa only [A, b, P, expandingDyadicRadius_succ] using hn
  have hqstep (k : ℕ) :
      IsHilbertSchmidt (q (expandingDyadicRadius R (k + 1)) - q (expandingDyadicRadius R k)) ∧
        hilbertSchmidtNorm (q (expandingDyadicRadius R (k + 1)) - q (expandingDyadicRadius R k)) ≤
          D * Real.exp (-η * expandingDyadicRadius R k) * Real.sqrt (relativeHeatMass Ω hfinite) := by
    have hk := expandingDyadicRadius_ge hR0 k
    have hk0 := hR0.trans hk
    have hs0 := hR0.trans (expandingDyadicRadius_ge hR0 (k + 1))
    rw [hq _ hs0, hq _ hk0]
    have h := fixedLowXCommutator_increment Ω hfinite hpos hd4 ε ha hδ hδt htT
      hl hl2 (hR.trans hk) hp0 r hr
    refine ⟨by simpa only [b, P, expandingDyadicRadius_succ] using h.1, ?_⟩
    have hn := h.2.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (hDdecay _ hk0)) (Real.sqrt_nonneg _))
    simpa only [b, P, expandingDyadicRadius_succ] using hn
  obtain ⟨n, hn⟩ := exists_nat_ge (frozenRadialUpperBound ε ((d : ℝ) / 2) t)
  have hnR : frozenRadialUpperBound ε ((d : ℝ) / 2) t ≤ expandingDyadicRadius R n :=
    hn.trans ((le_add_of_nonneg_left hR0).trans (expandingDyadicRadius_ge_add hR n))
  have hn0 := hR0.trans (expandingDyadicRadius_ge hR0 n)
  have haeq : A (expandingDyadicRadius R n) hn0 =
      fixedDampedNumerator Ω ε a ha t l (hδ.trans_le hδt) hl r hr τ hτ :=
    fixedLowXDampedNumerator_eq_untruncated Ω ε ha hδ hδt hl hn0 r hr τ hτ hnR
  have hbeq : b (expandingDyadicRadius R n) hn0 =
      fixedReference ε a ha t l (hδ.trans_le hδt) hl r hr :=
    fixedLowXReference_eq_untruncated ε ha hδ hδt hl hn0 r hr hnR
  have hgresult := hilbertSchmidt_dyadic_telescope_le g hC (Real.sqrt_nonneg _) hη hR hstep n
  have hqresult := hilbertSchmidt_dyadic_telescope_le q hD (Real.sqrt_nonneg _) hη hR hqstep n
  rw [hg _ hn0, hg _ hR0, haeq, hbeq] at hgresult
  rw [hq _ hn0, hq _ hR0, hbeq] at hqresult
  exact ⟨⟨hgresult.1, hgresult.2.trans_eq (by dsimp only [η]; ring)⟩,
    ⟨hqresult.1, hqresult.2.trans_eq (by dsimp only [η]; ring)⟩⟩

end HighDimensionalNeumannPolya
