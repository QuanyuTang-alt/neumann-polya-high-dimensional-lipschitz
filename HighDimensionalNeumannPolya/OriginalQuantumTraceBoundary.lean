module

public import HighDimensionalNeumannPolya.LocalQuantumLogBoundary
public import HighDimensionalNeumannPolya.RealQuantumFiniteNuclearBlock
public import HighDimensionalNeumannPolya.OriginalEigenvalueSign
public import HighDimensionalNeumannPolya.OrdinaryShiftedAnalyticFamily

/-!
Boundary-count identities for the literal quantum trace logarithms.
All local finite-resolution, eigenvalue-sign, and resolvent premises
are discharged for the central family at regular nonnegative real
parameters and for the ordinary family throughout its admissible
real active interval. The unshifted identity is retained as a corollary.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem centralSignedAnalyticFamily_traceLog_boundary
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (hd : 0 < d) {a δ t s Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s) (hs₂ : s ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    (hΛ : 0 < Λ)
    (hreg : (Λ : ℂ) ∉ spectrum ℂ (centralSignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) r b (s : ℂ)).operator)
    {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u l (𝓝 0)) (hupos : ∀ᶠ i in l, 0 < u i) :
    Tendsto (fun i => (operatorTrace (TraceOperator.spectralLog
      (centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
        r b ((s : ℂ) + Complex.I * u i)) Λ).operator).im) l
      (𝓝 ((Module.finrank ℂ (positiveSpectralSubspace
        ((centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt) r b (s : ℂ)).operator -
          (Λ : ℂ) • 1)) : ℝ) * Real.pi)) := by
  have huC : Tendsto (fun i => (u i : ℂ)) l (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp hu
  have hγ : Tendsto (fun i => (s : ℂ) + Complex.I * u i) l (𝓝 (s : ℂ)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul huC)
  have hule : ∀ᶠ i in l, u i ≤ 1 / 2 :=
    (hu.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hi => hi.le
  apply tendsto_spectralLog_im_of_localFiniteNuclearResolution
    (centralSignedAnalyticFamily_localFiniteNuclearResolution Ω hfinite ε ha hδ hδt
      hs r hr b hbreal hΛ hreg)
    (centralSignedAnalyticFamily_real_selfAdjoint Ω hfinite ε ha
      (hδ.trans_le hδt) r s b hbreal) hΛ hγ
  · filter_upwards [hupos, hule] with i hi hle
    intro R hR
    exact (centralSignedAnalyticFamily_resolvent Ω hfinite ε hd ha hδ hδt hs hs₂
      hR hε hi hle r hr b hb hbreal hangular).1
  · filter_upwards [hupos, hule] with i hi hle
    intro μ v hv he hm
    exact centralSignedAnalyticFamily_eigenvalue_im_neg Ω hfinite ε hd ha hδ hδt hs hs₂
      hε hi hle r hr b hb hbreal hangular hv he hm

theorem ordinarySignedAnalyticFamily_traceLog_boundary
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a δ t l₀ s σ Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l₀) (hl₂ : l₀ ≤ 2)
    (hεpos : 0 < (ε : ℝ)) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    (hΛ : 0 < Λ)
    (hreg : (Λ : ℂ) ∉ spectrum ℂ (ordinarySignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) l₀ r j σ b (s : ℂ)).operator)
    {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u l (𝓝 0)) (hupos : ∀ᶠ i in l, 0 < u i) :
    Tendsto (fun i => (operatorTrace (TraceOperator.spectralLog
      (ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
        l₀ r j σ b ((s : ℂ) + Complex.I * u i)) Λ).operator).im) l
      (𝓝 ((Module.finrank ℂ (positiveSpectralSubspace
        ((ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
          l₀ r j σ b (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) * Real.pi)) := by
  have huC : Tendsto (fun i => (u i : ℂ)) l (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp hu
  have hγ : Tendsto (fun i => (s : ℂ) + Complex.I * u i) l (𝓝 (s : ℂ)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul huC)
  have he : 0 < (ε : ℝ) * decayWeight j.val := mul_pos hεpos (decayWeight_pos _)
  have hule : ∀ᶠ i in l, u i ≤ ε * decayWeight j.val :=
    (hu.eventually (Iio_mem_nhds he)).mono fun _ hi => hi.le
  apply tendsto_spectralLog_im_of_localFiniteNuclearResolution
    (ordinarySignedAnalyticFamily_localFiniteNuclearResolution Ω hfinite ε
      ha hδ hδt hl hε hεδ r hr j hσ hs b hbreal hΛ hreg)
    (ordinarySignedAnalyticFamily_real_selfAdjoint Ω hfinite ε ha
      (hδ.trans_le hδt) l₀ r j σ s b hbreal) hΛ hγ
  · filter_upwards [hupos, hule] with i hi hle
    intro R hR
    exact (ordinarySignedAnalyticFamily_shifted_resolvent Ω hfinite ε ha hδ hδt hl hl₂
      hR hε hεδ r hr j hσ hs hi hle b hb hbreal hangular).1
  · filter_upwards [hupos, hule] with i hi hle
    intro μ v hv he hm
    exact ordinarySignedAnalyticFamily_shifted_eigenvalue_im_neg Ω hfinite ε ha hδ hδt
      hl hl₂ hε hεδ r hr j hσ hs hi hle b hb hbreal hangular hv he hm

theorem ordinarySignedAnalyticFamily_traceLog_boundary_zero
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a δ t l₀ σ Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l₀) (hl₂ : l₀ ≤ 2)
    (hεpos : 0 < (ε : ℝ)) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    (hΛ : 0 < Λ)
    (hreg : (Λ : ℂ) ∉ spectrum ℂ (ordinarySignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) l₀ r j σ b (0 : ℂ)).operator)
    {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u l (𝓝 0)) (hupos : ∀ᶠ i in l, 0 < u i) :
    Tendsto (fun i => (operatorTrace (TraceOperator.spectralLog
      (ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
        l₀ r j σ b (Complex.I * u i)) Λ).operator).im) l
      (𝓝 ((Module.finrank ℂ (positiveSpectralSubspace
        ((ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
          l₀ r j σ b (0 : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) * Real.pi)) := by
  have he : 0 < (ε : ℝ) * decayWeight j.val := mul_pos hεpos (decayWeight_pos _)
  have hs : |(0 : ℝ)| ≤ ε * decayWeight j.val := by simpa only [abs_zero] using he.le
  simpa only [Complex.ofReal_zero, zero_add] using
    ordinarySignedAnalyticFamily_traceLog_boundary Ω hfinite ε ha hδ hδt hl hl₂
      hεpos hε hεδ r hr j hσ hs b hb hbreal hangular hΛ
      (by simpa only [Complex.ofReal_zero] using hreg) hu hupos

end HighDimensionalNeumannPolya
