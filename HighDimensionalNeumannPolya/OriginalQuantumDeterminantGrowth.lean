module

public import HighDimensionalNeumannPolya.LocalFiniteDeterminantGrowth
public import HighDimensionalNeumannPolya.RegularLowerSpectralThreshold
public import HighDimensionalNeumannPolya.OrdinaryShiftedAnalyticFamily
public import HighDimensionalNeumannPolya.RealQuantumFiniteNuclearBlock

/-!
Both original quantum families have an actual finite analytic determinant
of at most logarithmic growth near every admissible real parameter,
including threshold equalities. A lower regular projection selects
exactly the spectrum at or above the given positive threshold.
All original analyticity and nonvanishing premises are discharged.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

theorem tendsto_realUpperPath (s : ℝ) :
    Tendsto (fun u : ℝ => (s : ℂ) + Complex.I * u) (𝓝[>] 0) (𝓝 (s : ℂ)) := by
  have hu : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa only [mul_zero, add_zero] using
    tendsto_const_nhds.add (tendsto_const_nhds.mul hu)

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem ordinarySignedAnalyticFamily_inclusive_determinant_growth
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l s σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hεpos : 0 < (ε : ℝ))
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    (hΛ : 0 < Λ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < Λ ∧
      (ρ : ℂ) ∉ spectrum ℂ (ordinarySignedAnalyticFamily Ω hfinite ε ha
        (hδ.trans_le hδt) l r j σ b (s : ℂ)).operator ∧
      (∀ μ : ℝ, (μ : ℂ) ∈ spectrum ℂ (ordinarySignedAnalyticFamily Ω hfinite ε ha
        (hδ.trans_le hδt) l r j σ b (s : ℂ)).operator → (ρ < μ ↔ Λ ≤ μ)) ∧
      HasLocalFiniteDeterminantGrowth (ordinarySignedAnalyticFamily Ω hfinite ε ha
        (hδ.trans_le hδt) l r j σ b) s ρ Λ := by
  have hself := ordinarySignedAnalyticFamily_real_selfAdjoint Ω hfinite ε ha
    (hδ.trans_le hδt) l r j σ s b hbreal
  obtain ⟨ρ, hhalf, hρΛ, hreg, hselect⟩ :=
    exists_regularLowerSpectralThreshold _ hself (half_pos hΛ) (half_lt_self hΛ)
  have hρ : 0 < ρ := (half_pos hΛ).trans hhalf
  refine ⟨ρ, hρ, hρΛ, hreg, hselect, ?_⟩
  apply localFiniteNuclearResolution_determinant_growth
    (ordinarySignedAnalyticFamily_localFiniteNuclearResolution Ω hfinite ε ha hδ hδt
      hl hε hεδ r hr j hσ hs b hbreal hρ hreg) hΛ (tendsto_realUpperPath s)
  have he : 0 < (ε : ℝ) * decayWeight j.val := mul_pos hεpos (decayWeight_pos _)
  have hule : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ ε * decayWeight j.val :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds he)).mono fun _ h => h.le
  filter_upwards [self_mem_nhdsWithin, hule] with u hu hle
  intro R hR
  exact (ordinarySignedAnalyticFamily_shifted_resolvent Ω hfinite ε ha hδ hδt
    hl hl₂ hR hε hεδ r hr j hσ hs hu hle b hb hbreal hangular).1

theorem centralSignedAnalyticFamily_inclusive_determinant_growth
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (hd : 0 < d) {a δ t s Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s) (hs₂ : s ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    (hΛ : 0 < Λ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < Λ ∧
      (ρ : ℂ) ∉ spectrum ℂ (centralSignedAnalyticFamily Ω hfinite ε ha
        (hδ.trans_le hδt) r b (s : ℂ)).operator ∧
      (∀ μ : ℝ, (μ : ℂ) ∈ spectrum ℂ (centralSignedAnalyticFamily Ω hfinite ε ha
        (hδ.trans_le hδt) r b (s : ℂ)).operator → (ρ < μ ↔ Λ ≤ μ)) ∧
      HasLocalFiniteDeterminantGrowth (centralSignedAnalyticFamily Ω hfinite ε ha
        (hδ.trans_le hδt) r b) s ρ Λ := by
  have hself := centralSignedAnalyticFamily_real_selfAdjoint Ω hfinite ε ha
    (hδ.trans_le hδt) r s b hbreal
  obtain ⟨ρ, hhalf, hρΛ, hreg, hselect⟩ :=
    exists_regularLowerSpectralThreshold _ hself (half_pos hΛ) (half_lt_self hΛ)
  have hρ : 0 < ρ := (half_pos hΛ).trans hhalf
  refine ⟨ρ, hρ, hρΛ, hreg, hselect, ?_⟩
  apply localFiniteNuclearResolution_determinant_growth
    (centralSignedAnalyticFamily_localFiniteNuclearResolution Ω hfinite ε ha hδ hδt
      hs r hr b hbreal hρ hreg) hΛ (tendsto_realUpperPath s)
  have hule : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ 1 / 2 :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  filter_upwards [self_mem_nhdsWithin, hule] with u hu hle
  intro R hR
  exact (centralSignedAnalyticFamily_resolvent Ω hfinite ε hd ha hδ hδt hs hs₂
    hR hε hu hle r hr b hb hbreal hangular).1

end HighDimensionalNeumannPolya
