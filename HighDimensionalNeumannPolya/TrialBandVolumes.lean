module

public import HighDimensionalNeumannPolya.TrialBand
public import HighDimensionalNeumannPolya.OriginalAngularVolume

/-! Uniform volume bounds used for choosing the finite quadrature. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

def bandRate (ε : ℝ≥0) := fullWeightExponent ε / 64

theorem bandRate_pos (ε : ℝ≥0) : 0 < bandRate ε := div_pos (fullWeightExponent_pos ε) (by norm_num)
theorem bandRate_le (ε : ℝ≥0) : bandRate ε ≤ 1/2 := by
  unfold bandRate
  linarith only [fullWeightExponent_le ε]

def bandDecay (ε : ℝ≥0) (v : Point d) :=
  Real.exp (-bandRate ε * momentumLength v ^ 2)

theorem bandDecay_pos (ε : ℝ≥0) (v : Point d) : 0 < bandDecay ε v := Real.exp_pos _
theorem bandDecay_le (ε : ℝ≥0) (v : Point d) : bandDecay ε v ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (bandRate_pos ε).le) (sq_nonneg _))

def slotBand (i : SignedSlot d) :=
  physicalMomentum ⁻¹' coordinateBand (primaryCompleteRowBand i) (1/5)

theorem slotBand_measurable (i : SignedSlot d) : MeasurableSet (slotBand i) :=
  (measurableSet_coordinateBand _ _).preimage (by unfold physicalMomentum; fun_prop)

theorem slotBand_zero (i : SignedSlot d) {ξ : Point d} (hξ : ξ ∉ slotBand i) :
    slotSymbol i ξ = 0 := primaryCompleteOutputWeight_band i (physicalMomentum ξ) hξ

theorem slotSymbol_sq (i : SignedSlot d) (ξ : Point d) : slotSymbol i ξ ^ 2 ≤ 1 := by
  have ht : |slotSymbol i ξ| ≤ 1 := by
    rw [← Real.norm_eq_abs]; exact primaryOutputWeight_norm_le (signedSteps d) i _
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans_eq (one_pow _)

def bandConstant (ε : ℝ≥0) (T : ℝ) :=
  uniformAngularVolumeConstant ε 0 T * Real.exp (1/32)

theorem bandConstant_nonneg (ε : ℝ≥0) (T : ℝ) : 0 ≤ bandConstant ε T :=
  mul_nonneg (uniformAngularVolumeConstant_nonneg _ _ _) (Real.exp_pos _).le

variable {ε : ℝ≥0} {T t : ℝ} {e : Point d}

structure BandVolumes (ε : ℝ≥0) (T t : ℝ) (e : Point d) : Prop where
  dim : 0 < d
  time : 0 ≤ t
  top : t ≤ T
  scale : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ)^2) ≤ (d : ℝ)/2
  angular : ∀ s : Finset (Fin d),
    (∫ ξ, fullBandFrequencyWeight ε 0 (fullWeightExponent ε) t e s ξ) ≤
      uniformAngularVolumeConstant ε 0 T * Real.exp (-(s.card:ℝ)/32) * unitWeyl d
  overlap : ∀ v : Point d, (∫ ξ, frozenPolynomialOverlap ε 6 t e v ξ) ≤
    frozenOverlapMassBound ε 6 T * bandDecay ε v ^ 2 * unitWeyl d

theorem bandVolumes_eventually (ε : ℝ≥0) (hT : 0 ≤ T) :
    ∀ᶠ d : ℕ in Filter.atTop, ∀ t, 0 ≤ t → t ≤ T → ∃ e : Point d, BandVolumes ε T t e := by
  obtain ⟨D,hD⟩ := uniform_fullBandFrequencyWeight ε hT 0
  obtain ⟨D',hD'⟩ := uniform_frozenPolynomialOverlap ε hT 6
  have ht : Filter.Tendsto (fun n : ℕ => (n:ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop D,Filter.eventually_ge_atTop D',
    Filter.eventually_ge_atTop 1,
    ht.eventually (Filter.eventually_ge_atTop (4*(T+40*ε+1600*(ε:ℝ)^2)))]
    with d hd hd' hd₁ hd₂ t ht ht'
  obtain ⟨e,he,_⟩ := exists_physicalDisplacementDirection hd₁ (0 : Point d)
  refine ⟨e,hd₁,ht,ht',?_,fun s => (div_le_iff₀ (unitWeyl_pos hd₁)).mp
    (hD d hd t ht ht' e he s),fun v => ?_⟩
  · rw [abs_of_nonneg ht]
    linarith only [hd₂,ht']
  rw [bandDecay,sq,← Real.exp_add,bandRate,show ∀ x y : ℝ,
    -(x/64)*y + -(x/64)*y = -x*y/32 by intros; ring]
  exact (div_le_iff₀ (unitWeyl_pos hd₁)).mp (hD' d hd' t ht ht' e he v)

end HighDimensionalNeumannPolya
