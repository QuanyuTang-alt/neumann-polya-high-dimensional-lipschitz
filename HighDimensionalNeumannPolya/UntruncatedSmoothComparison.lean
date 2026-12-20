module

public import HighDimensionalNeumannPolya.UntruncatedDefectControl
public import HighDimensionalNeumannPolya.ProjectionIntertwiner

/-!
Uniform bounds for both literal untruncated defects and their smooth
functional calculus. The constants are independent of every positive
damping parameter.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem hilbertSchmidt_bound_from_tail {A A₀ : H →L[ℂ] H} {C C₀ ρ B : ℝ}
    (hC : 0 ≤ C) (hρ : ρ ≤ 1) (hB : 0 ≤ B)
    (htail : IsHilbertSchmidt (A - A₀) ∧ hilbertSchmidtNorm (A - A₀) ≤ C * ρ * B)
    (hbase : IsHilbertSchmidt A₀ ∧ hilbertSchmidtNorm A₀ ≤ C₀ * B) :
    IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤ (C + |C₀|) * B := by
  have he : A = (A - A₀) + A₀ := by abel
  refine ⟨he ▸ htail.1.add hbase.1, ?_⟩
  rw [he]
  apply (hilbertSchmidtNorm_add_le htail.1 hbase.1).trans
  have hn := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hρ hC).trans_eq (mul_one C)) hB
  have hn₀ := mul_le_mul_of_nonneg_right (le_abs_self C₀) hB
  nlinarith only [htail.2, hbase.2, hn, hn₀]

theorem twoDefects_of_relative_and_commutator {A b P : H →L[ℂ] H}
    (hPP : P * P = P) (hnP : ‖P‖ ≤ 1) (hnQ : ‖1 - P‖ ≤ 1)
    {C D B : ℝ}
    (hA : IsHilbertSchmidt (A - b * P) ∧ hilbertSchmidtNorm (A - b * P) ≤ C * B)
    (hb : IsHilbertSchmidt (b * P - P * b) ∧ hilbertSchmidtNorm (b * P - P * b) ≤ D * B) :
    IsHilbertSchmidt (A * P - P * b) ∧ IsHilbertSchmidt (A * (1 - P)) ∧
      hilbertSchmidtNorm (A * P - P * b) + hilbertSchmidtNorm (A * (1 - P)) ≤
        (2 * C + D) * B := by
  have he : A * P - P * b = (A - b * P) * P + (b * P - P * b) := by
    simp only [sub_mul, mul_assoc, hPP]
    abel
  have heQ : A * (1 - P) = (A - b * P) * (1 - P) := by
    simp only [sub_mul, mul_sub, mul_one, mul_assoc, hPP]
    abel
  have hP : IsHilbertSchmidt ((A - b * P) * P) := by
    simpa only [← ContinuousLinearMap.mul_def] using hA.1.comp_right P
  have hQ : IsHilbertSchmidt ((A - b * P) * (1 - P)) := by
    simpa only [← ContinuousLinearMap.mul_def] using
      hA.1.comp_right (L := H) ((1 : H →L[ℂ] H) - P)
  have hn₁ := (hilbertSchmidtNorm_add_le hP hb.1).trans
    (add_le_add (hilbertSchmidtNorm_mul_contraction_right hA.1 hnP) (le_refl _))
  have hn₂ := hilbertSchmidtNorm_mul_contraction_right hA.1 hnQ
  rw [← he] at hn₁
  rw [← heQ] at hn₂
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    exact hP.add hb.1
  · rw [heQ]
    exact hQ
  · calc
      _ ≤ (hilbertSchmidtNorm (A - b * P) + hilbertSchmidtNorm (b * P - P * b)) +
          hilbertSchmidtNorm (A - b * P) := add_le_add hn₁ hn₂
      _ ≤ (C * B + D * B) + C * B := add_le_add (add_le_add hA.2 hb.2) hA.2
      _ = _ := by ring

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem fixedDampedNumerator_selfAdjoint (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a t l : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    IsSelfAdjoint (fixedDampedNumerator Ω ε a ha t l ht hl r hr τ hτ) := by
  let R := max 0 (frozenRadialUpperBound ε ((d : ℝ) / 2) t)
  rw [← fixedLowXDampedNumerator_eq_untruncated Ω ε ha ht le_rfl hl (le_max_left _ _) r hr τ hτ
    (le_max_right _ _) (R := R)]
  exact fixedLowXDampedNumerator_selfAdjoint Ω ε ha ht le_rfl hl (le_max_left _ _) r hr τ hτ

set_option maxHeartbeats 800000 in
theorem uniform_fixedOperatorDefects (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
            ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 → ∀ r : Point d,
              ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                  let P := positionProjection Ω
                  let A := fixedDampedNumerator Ω ε a ha t l (hδ.trans_le hδt) hl r hr τ hτ
                  let b := fixedReference ε a ha t l (hδ.trans_le hδt) hl r hr
                  (IsHilbertSchmidt (A - b * P) ∧ hilbertSchmidtNorm (A - b * P) ≤
                    C * Real.sqrt (relativeHeatMass Ω hfinite)) ∧
                  (IsHilbertSchmidt (b * P - P * b) ∧ hilbertSchmidtNorm (b * P - P * b) ≤
                    D * Real.sqrt (relativeHeatMass Ω hfinite)) := by
  obtain ⟨C, D, hC, hD, d₀, htail⟩ := uniform_fixedOperatorDefects_radial_tail ε ha hδ (T := T)
  obtain ⟨d₁, hd₁⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  refine ⟨C + |fixedLowXNumeratorDefectConstant ε a ha δ T 2|,
    D + |fixedLowXReferenceCommutatorConstant ε a ha δ T 2|,
    add_nonneg hC (abs_nonneg _), add_nonneg hD (abs_nonneg _),
    max d₀ (max d₁ 4), ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr τ hτ
  have hdd₀ : d₀ ≤ d := (le_max_left _ _).trans hd
  have hd' := (le_max_right _ _).trans hd
  have hd4 : 4 ≤ d := (le_max_right d₁ 4).trans hd'
  have hdd : (d₁ : ℝ) ≤ d := by exact_mod_cast (le_max_left d₁ 4).trans hd'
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
  have h := htail d hdd₀ Ω hfinite hpos t hδt htT l hl hl2 1 le_rfl r hr τ hτ
  have hbase := convexDampedNumerator_defect_control Ω hfinite hpos hd4 ε ha hδ hδt htT
    hl hl2 (by norm_num : (0 : ℝ) ≤ 1) (le_rfl : (0 : ℝ) ≤ 0) (by norm_num) hp r hr τ hτ
  have hbase' := convexReference_commutator_control Ω hfinite hpos hd4 ε ha hδ hδt htT
    hl hl2 (by norm_num : (0 : ℝ) ≤ 1) (le_rfl : (0 : ℝ) ≤ 0) (by norm_num) hp0 r hr
  have hA := (convexDampedNumerator_endpoints Ω ε ha hδ hδt hl
    (by norm_num : (0 : ℝ) ≤ 1) r hr τ hτ).1
  have hb := (convexReference_endpoints ε ha hδ hδt hl (by norm_num : (0 : ℝ) ≤ 1) r hr).1
  dsimp only at hbase hbase'
  rw [hA, hb, show (2 : ℝ) * 1 = 2 by ring] at hbase
  rw [hb, show (2 : ℝ) * 1 = 2 by ring] at hbase'
  have hρ : Real.exp (-(fullWeightExponent ε / 16) * 1) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [fullWeightExponent_pos ε])
  exact ⟨hilbertSchmidt_bound_from_tail hC hρ (Real.sqrt_nonneg _) h.1 hbase,
    hilbertSchmidt_bound_from_tail hD hρ (Real.sqrt_nonneg _) h.2 hbase'⟩

set_option maxHeartbeats 600000 in
theorem uniform_fixedDampedNumerator_smooth {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
            ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
              let A := fixedDampedNumerator Ω ε a ha t l (hδ.trans_le hδt) hl r hr τ hτ
              let b := fixedReference ε a ha t l (hδ.trans_le hδt) hl r hr
              IsHilbertSchmidt (cfc (fun z : ℂ => f z.re) A -
                cfc (fun z : ℂ => f z.re) b * positionProjection Ω) ∧
                hilbertSchmidtNorm (cfc (fun z : ℂ => f z.re) A -
                  cfc (fun z : ℂ => f z.re) b * positionProjection Ω) ≤
                    C * Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨C, D, hC, hD, d₀, h⟩ := uniform_fixedOperatorDefects ε ha hδ (T := T)
  let L := 3 * (2 * Real.pi)⁻¹ * ∫ u : ℝ, ‖angularFourierTransform (deriv f) u‖
  have hL : 0 ≤ L := mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨L * (2 * C + D), mul_nonneg hL (by positivity), d₀, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr τ hτ
  have hdef := h d hd Ω hfinite hpos t hδt htT l hl hl2 r hr τ hτ
  have htwo := twoDefects_of_relative_and_commutator (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (norm_positionComplement_le Ω) hdef.1 hdef.2
  have hcfc := smoothCfc_twoDefect_control hf hcomp hf₀
    (fixedDampedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt) hl r hr τ hτ)
    (fixedReference_selfAdjoint ε ha (hδ.trans_le hδt) hl r hr)
    (positionProjection_selfAdjoint Ω) htwo.1 htwo.2.1
  refine ⟨hcfc.1, hcfc.2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left htwo.2.2 hL).trans_eq (by dsimp only [L]; ring)

end HighDimensionalNeumannPolya
