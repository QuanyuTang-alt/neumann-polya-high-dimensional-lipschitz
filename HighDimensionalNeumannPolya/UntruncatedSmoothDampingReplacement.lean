module

public import HighDimensionalNeumannPolya.UntruncatedSmoothComparison
public import HighDimensionalNeumannPolya.UntruncatedNumeratorClasses
public import HighDimensionalNeumannPolya.SmoothDampingTraceControl

/-!
The full smooth trace replacement for the actual untruncated squared
position numerator. The dimension threshold and the error constant are
chosen before every domain, row and positive damping parameter at most one.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

set_option maxHeartbeats 1000000 in
theorem uniform_fixedSmoothTrace_damping_replacement {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδT : δ ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞),
        0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
            ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              ∀ τ : ℝ≥0, ∀ hτ : 0 < τ, τ ≤ 1 →
                let A := fixedDampedNumerator Ω ε a ha t l (hδ.trans_le hδt) hl r hr τ hτ
                let Q := fixedSquareNumerator Ω ε a ha t l (hδ.trans_le hδt) hl r hr
                IsTraceClass (cfc (fun z : ℂ => f z.re) A) ∧
                  IsTraceClass (cfc (fun z : ℂ => f z.re) Q) ∧
                  ‖operatorTrace (cfc (fun z : ℂ => f z.re) Q) -
                    operatorTrace (cfc (fun z : ℂ => f z.re) A)‖ ≤
                      (τ : ℝ) * K * relativeHeatMass Ω hfinite := by
  have hfd := (contDiff_infty_iff_deriv.mp hf).2
  obtain ⟨q, _, hq, _⟩ := smoothDerivative_bounded_lipschitz hf hcomp
  obtain ⟨Cg, hCg, dg, hg⟩ :=
    uniform_fixedDampedNumerator_smooth hfd hcomp.deriv hf' ε ha hδ (T := T)
  obtain ⟨C, D, _, hD, dc, hc⟩ := uniform_fixedOperatorDefects ε ha hδ (T := T)
  obtain ⟨C₂, C₁, hC₂, hC₁, dr, hrp⟩ := uniform_fixedNumerator_damping_replacement ε ha hδ hδT
  let L := smoothTraceFourierConstant f
  have hL : 0 ≤ L := smoothTraceFourierConstant_nonneg f
  let K := (Cg + L * D) * C₂ + (q : ℝ) * C₁ + L * C₂ ^ 2 / 2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨d₁, hd₁⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  refine ⟨K, hK, max (max dg dc) (max dr (max d₁ 4)), ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr τ hτ hτ1
  have hdgc := (le_max_left _ _).trans hd
  have hdr1 := (le_max_right _ _).trans hd
  have hdg : dg ≤ d := (le_max_left _ _).trans hdgc
  have hdc : dc ≤ d := (le_max_right _ _).trans hdgc
  have hdr : dr ≤ d := (le_max_left _ _).trans hdr1
  have hd14 := (le_max_right _ _).trans hdr1
  have hd4 : 4 ≤ d := (le_max_right d₁ 4).trans hd14
  have hdd : (d₁ : ℝ) ≤ d := by exact_mod_cast (le_max_left d₁ 4).trans hd14
  have ht : 0 < t := hδ.trans_le hδt
  have hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)]
    linarith only [hd₁, hdd, htT]
  let A := fixedDampedNumerator Ω ε a ha t l (hδ.trans_le hδt) hl r hr τ hτ
  let Q := fixedSquareNumerator Ω ε a ha t l (hδ.trans_le hδt) hl r hr
  let Δ := Q - A
  let b := fixedReference ε a ha t l (hδ.trans_le hδt) hl r hr
  let F := cfc (fun z : ℂ => deriv f z.re) b
  let P := positionProjection Ω
  have hSA : IsSelfAdjoint A := fixedDampedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt) hl r hr τ hτ
  have hSQ : IsSelfAdjoint Q := fixedSquareNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt) hl r hr
  have hSb : IsSelfAdjoint b := fixedReference_selfAdjoint ε ha (hδ.trans_le hδt) hl r hr
  have hHSA : IsHilbertSchmidt A := fixedDampedNumerator_isHilbertSchmidt Ω hfinite hpos hd4 ε
    ha hδ hδt htT hl hl2 hp r hr τ hτ
  have hG := hg d hdg Ω hfinite hpos t hδt htT l hl hl2 r hr τ hτ
  have hbc := (hc d hdc Ω hfinite hpos t hδt htT l hl hl2 r hr τ hτ).2
  have hFc := smoothCfc_intertwiner_control hfd hcomp.deriv hf' hSb hSb P hbc.1
  have hnFc : hilbertSchmidtNorm (F * P - P * F) ≤
      (L * D) * Real.sqrt (relativeHeatMass Ω hfinite) :=
    (hFc.2.trans (mul_le_mul_of_nonneg_left hbc.2 hL)).trans_eq (by
      dsimp only [L, smoothTraceFourierConstant]; ring)
  obtain ⟨m, hm, hmb, _, _⟩ :=
    fixedReference_derivative_symbol_data hf hf' q hq Ω hfinite ε ha (hδ.trans_le hδt) hl r hr
  change F = m.operator volume at hm
  have hΔ := hrp d hdr Ω hfinite hpos t hδt htT l hl hl2 r hr τ hτ m
  have hPF : IsTraceClass (P * F * Δ) := by
    rw [hm]
    exact hΔ.2.2.1
  have hnPF : ‖operatorTrace (P * F * Δ)‖ ≤ (τ : ℝ) * ((q : ℝ) * C₁) * relativeHeatMass Ω hfinite := by
    rw [hm]
    exact hΔ.2.2.2.trans_eq (by rw [hmb]; ring)
  have hτ0 : (0 : ℝ) ≤ τ := τ.coe_nonneg
  have hτle : (τ : ℝ) ≤ 1 := by exact_mod_cast hτ1
  have hresult := smooth_trace_damping_replacement hf hcomp hf₀ hf' hSA (hSQ.sub hSA) hHSA
    (relativeHeatMass_nonneg Ω hfinite hpos hd4) hτ0 hτle hC₂ hCg (mul_nonneg hL hD)
    hΔ.1 hΔ.2.1 hG.1 hG.2 hFc.1 hnFc hPF hnPF
  have he : A + Δ = Q := by dsimp only [Δ]; abel
  rw [he] at hresult
  exact hresult

end HighDimensionalNeumannPolya
