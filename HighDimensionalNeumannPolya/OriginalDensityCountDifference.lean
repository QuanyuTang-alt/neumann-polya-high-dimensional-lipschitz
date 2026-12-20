module

public import HighDimensionalNeumannPolya.OriginalAlmostAnalyticBoundary
public import HighDimensionalNeumannPolya.AlmostAnalyticBoundaryEstimate

/-!
The literal integrated quantum-minus-classical counts. Original source
holomorphy and the original almost-analytic density limit discharge the
boundary premises; only a strip estimate is needed to invoke the area
tool. These are intermediate analytic lemmas, not final target theorems.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def centralSignedDensityCountDifference
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (r : Point d)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) : ℝ :=
  (∫ s in K, ρ s * ((Module.finrank ℂ (positiveSpectralSubspace
    ((centralSignedAnalyticFamily Ω hfinite ε ha ht r
      (angularBoundedSymbol b hb hv) (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) * Real.pi)) -
    domainVolume (Ω : Set (Point d)) * ∫ s in K, ρ s * (Real.pi * ∫ ξ,
      scalarBoundaryCount (centralScalarBoundaryValue ε a t r b s ξ) Λ)

theorem exists_centralSignedDensityCountDifference_bound
    {ρ χ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hχ : ContDiff ℝ ∞ χ)
    {R : ℝ} (hR : 0 < R) (hcut : ∀ v ∈ Icc (0 : ℝ) R, χ v = 1)
    (hχtop : χ 1 = 0) (N q : ℕ) (hq : q ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ U ∈ Ioc (0 : ℝ) (1 / 2),
      ∀ x y : ℝ, x ≤ y → x ∉ tsupport ρ → y ∉ tsupport ρ → Icc x y ⊆ Icc 0 2 →
        ∀ d : ℕ, ∀ Ω : Opens (Point d),
          ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞),
          ∀ ε : ℝ≥0, ∀ _hd : 0 < d, ∀ a δ t Λ : ℝ, ∀ ha : 0 < a,
            ∀ hδ : 0 < δ, ∀ hδt : δ ≤ t, (ε : ℝ) ≤ 1 / 1000 →
              ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                0 < Λ → ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                  ∀ hv : ∀ y, |b y| ≤ 1,
                    (∀ z, physicalXSymbol ε ((d : ℝ) / 2) t z ≤ 0 → b z = 0) →
                      (∀ z, b z ≠ 0 → ∀ i : Fin d, |z i| ≤ 1 / 5) →
                        ∀ B : ℝ, 0 ≤ B →
                          (∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y,
                            ‖centralSignedLogAnalyticDifference Ω hfinite ε ha
                              (hδ.trans_le hδt) r b hb hv Λ ((s : ℂ) + Complex.I * u)‖ ≤
                                B * u⁻¹ ^ q) →
                          |centralSignedDensityCountDifference Ω hfinite ε ha
                            (hδ.trans_le hδt) r b hb hv Λ ρ (Icc x y)| ≤
                              B * C * (U ^ (N + 1))⁻¹ *
                                (U ^ (N - q + 1) / ((N - q : ℕ) + 1 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_almostAnalytic_density_boundary_bound hρ hc hχ hR hcut hχtop N q hq
  refine ⟨C, hC, ?_⟩
  intro U hU x y hxy hleft hright hsub d Ω hfinite ε hd a δ t Λ ha hδ hδt
    hε r hr hΛ b hb hv hsource hang B hB hnorm
  apply hbound U ⟨hU.1, hU.2.trans (by norm_num)⟩ x y hxy hleft hright B hB
    (centralSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt) r b hb hv Λ)
  · intro s hs u hu
    simpa only [mul_comm Complex.I] using
      centralSignedLogAnalyticDifference_differentiable Ω hfinite ε hd ha hδ hδt
        (hsub hs).1 (hsub hs).2 hΛ hε hu.1 (hu.2.trans hU.2) r hr b hb hv hsource hang
  · intro u hu s hs
    simpa only [mul_comm Complex.I] using hnorm u hu s hs
  · exact centralSignedLogAnalyticDifference_almostAnalytic_boundary Ω hfinite ε hd
      ha hδ hδt hε r hr hΛ b hb hv hsource hang isCompact_Icc hsub hρ hχ
        hU.1 hR N hcut

end HighDimensionalNeumannPolya
