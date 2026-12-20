module

public import HighDimensionalNeumannPolya.DiagonalQuantumSpectralDirection
public import HighDimensionalNeumannPolya.LocalQuantumLogBoundary
public import HighDimensionalNeumannPolya.LocalFiniteNuclearBlock

/-!
Local finite nuclear resolutions and exact imaginary trace-log
boundaries for the whole diagonal analytic families. The boundary
count is the dimension of the whole operator's positive spectral
subspace, with no additivity assertion about individual summands.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*}

theorem ordinaryDiagonalAnalyticFamily_localFiniteNuclearResolution
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) {δ t l x σ Λ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hx : |x| ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ) (hΛ : 0 < Λ)
    (hreg : (Λ : ℂ) ∉ spectrum ℂ
      (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b (x : ℂ)).operator) :
    HasLocalFiniteNuclearResolution (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b)
      x Λ := by
  have hh := ordinaryDiagonalAnalyticFamily_shifted_analyticAt Z s v ε hδ hδt hl
    hε hεδ r hr j hσ hx (le_refl 0)
    (mul_nonneg ε.coe_nonneg (decayWeight_pos j.val).le) b
  apply exists_localFiniteNuclearResolution
    (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hh) _ hΛ hreg
  exact Eventually.of_forall fun u =>
    ordinaryDiagonalAnalyticFamily_real_selfAdjoint Z hZ s v hv ε t l r j σ u b hb

theorem centralDiagonalAnalyticFamily_localFiniteNuclearResolution
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) {δ t x Λ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hx : 0 ≤ x)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ) (hΛ : 0 < Λ)
    (hreg : (Λ : ℂ) ∉ spectrum ℂ
      (centralDiagonalAnalyticFamily Z s v ε t r b (x : ℂ)).operator) :
    HasLocalFiniteNuclearResolution (centralDiagonalAnalyticFamily Z s v ε t r b) x Λ := by
  have hh := centralDiagonalAnalyticFamily_analyticAt Z s v ε hδ hδt hx r hr b 0
  apply exists_localFiniteNuclearResolution
    (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hh) _ hΛ hreg
  exact Eventually.of_forall fun u =>
    centralDiagonalAnalyticFamily_real_selfAdjoint Z hZ s v hv ε t r u b hb

theorem centralDiagonalAnalyticFamily_traceLog_boundary
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) (hd : 0 < d) {δ t x Λ : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hx : 0 ≤ x) (hx₂ : x ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    (hΛ : 0 < Λ)
    (hreg : (Λ : ℂ) ∉ spectrum ℂ
      (centralDiagonalAnalyticFamily Z s v ε t r b (x : ℂ)).operator)
    {κ : Type*} {l : Filter κ} {u : κ → ℝ}
    (hu : Tendsto u l (𝓝 0)) (hupos : ∀ᶠ i in l, 0 < u i) :
    Tendsto (fun i => (operatorTrace (TraceOperator.spectralLog
      (centralDiagonalAnalyticFamily Z s v ε t r b
        ((x : ℂ) + Complex.I * u i)) Λ).operator).im) l
      (𝓝 ((Module.finrank ℂ (positiveSpectralSubspace
        ((centralDiagonalAnalyticFamily Z s v ε t r b (x : ℂ)).operator -
          (Λ : ℂ) • 1)) : ℝ) * Real.pi)) := by
  have huC : Tendsto (fun i => (u i : ℂ)) l (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp hu
  have hγ : Tendsto (fun i => (x : ℂ) + Complex.I * u i) l (𝓝 (x : ℂ)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul huC)
  have hule : ∀ᶠ i in l, u i ≤ 1 / 2 :=
    (hu.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hi => hi.le
  apply tendsto_spectralLog_im_of_localFiniteNuclearResolution
    (centralDiagonalAnalyticFamily_localFiniteNuclearResolution Z hZ s v hv ε
      hδ hδt hx r hr b hbreal hΛ hreg)
    (centralDiagonalAnalyticFamily_real_selfAdjoint Z hZ s v hv ε t r x b hbreal) hΛ hγ
  · filter_upwards [hupos, hule] with i hi hle
    intro R _hR
    exact (centralDiagonalAnalyticFamily_resolvent Z hZ s v hv ε hd (Λ := R)
      hδ hδt hx hx₂ hε hi hle r hr b hb hbreal hang).1
  · filter_upwards [hupos, hule] with i hi hle
    intro μ f hf he hm
    exact centralDiagonalAnalyticFamily_eigenvalue_im_neg Z hZ s v hv ε hd
      hδ hδt hx hx₂ hε hi hle r hr b hb hbreal hang hf he hm

theorem ordinaryDiagonalAnalyticFamily_traceLog_boundary
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) {δ t l₀ x σ Λ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l₀) (hl₂ : l₀ ≤ 2) (hεpos : 0 < (ε : ℝ))
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hx : |x| ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    (hΛ : 0 < Λ)
    (hreg : (Λ : ℂ) ∉ spectrum ℂ
      (ordinaryDiagonalAnalyticFamily Z s v ε t l₀ r j σ b (x : ℂ)).operator)
    {κ : Type*} {l : Filter κ} {u : κ → ℝ}
    (hu : Tendsto u l (𝓝 0)) (hupos : ∀ᶠ i in l, 0 < u i) :
    Tendsto (fun i => (operatorTrace (TraceOperator.spectralLog
      (ordinaryDiagonalAnalyticFamily Z s v ε t l₀ r j σ b
        ((x : ℂ) + Complex.I * u i)) Λ).operator).im) l
      (𝓝 ((Module.finrank ℂ (positiveSpectralSubspace
        ((ordinaryDiagonalAnalyticFamily Z s v ε t l₀ r j σ b (x : ℂ)).operator -
          (Λ : ℂ) • 1)) : ℝ) * Real.pi)) := by
  have huC : Tendsto (fun i => (u i : ℂ)) l (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp hu
  have hγ : Tendsto (fun i => (x : ℂ) + Complex.I * u i) l (𝓝 (x : ℂ)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul huC)
  have he : 0 < (ε : ℝ) * decayWeight j.val := mul_pos hεpos (decayWeight_pos _)
  have hule : ∀ᶠ i in l, u i ≤ ε * decayWeight j.val :=
    (hu.eventually (Iio_mem_nhds he)).mono fun _ hi => hi.le
  apply tendsto_spectralLog_im_of_localFiniteNuclearResolution
    (ordinaryDiagonalAnalyticFamily_localFiniteNuclearResolution Z hZ s v hv ε
      hδ hδt hl hε hεδ r hr j hσ hx b hbreal hΛ hreg)
    (ordinaryDiagonalAnalyticFamily_real_selfAdjoint Z hZ s v hv ε t l₀ r j σ x b hbreal)
    hΛ hγ
  · filter_upwards [hupos, hule] with i hi hle
    intro R _hR
    exact (ordinaryDiagonalAnalyticFamily_shifted_resolvent Z hZ s v hv ε (Λ := R)
      hδ hδt hl hl₂ hε hεδ r hr j hσ hx hi hle b hb hbreal hang).1
  · filter_upwards [hupos, hule] with i hi hle
    intro μ f hf he hm
    exact ordinaryDiagonalAnalyticFamily_shifted_eigenvalue_im_neg Z hZ s v hv ε
      hδ hδt hl hl₂ hε hεδ r hr j hσ hx hi hle b hb hbreal hang hf he hm

end HighDimensionalNeumannPolya
