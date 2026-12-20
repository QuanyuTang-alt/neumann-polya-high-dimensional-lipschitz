module

public import HighDimensionalNeumannPolya.GridPhaseSlope
public import HighDimensionalNeumannPolya.GridPosition
public import HighDimensionalNeumannPolya.PlateauTranslation

/-! Trace bound for a directional commutator of a plateau. Difference
quotients are taken only after restricting the frequencies to a finite set. -/

@[expose] public noncomputable section
open MeasureTheory Filter FourierTransform Set TopologicalSpace
open scoped InnerProductSpace Topology NNReal ENNReal
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (b : OrthonormalBasis ι ℂ H) (ξ : ι → Point d) (F G : ι → ℝ)

def positionSlope (a : Point d → ℂ) (e : Point d) (t : ℝ) :=
  ((t⁻¹:ℝ):ℂ) • gridPosition b ξ F G (fun x => a (x+t • e) - a x)

omit [CompleteSpace H] in
theorem positionSlope_entry {a : Point d → ℂ} (ha : Integrable a) (e : Point d) (t : ℝ)
    (i j : ι) :
    gridEntry b (positionSlope b ξ F G a e t) i j =
      ((t⁻¹:ℝ):ℂ) * (translationPhase (t • e) (ξ i-ξ j) - 1) *
      gridEntry b (gridPosition b ξ F G a) i j := by
  have hf : 𝓕 (fun x => a (x+t • e)) =
      fun z => translationPhase (t • e) z * 𝓕 a z :=
    VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
      (innerₗ (Point d)) a (t • e)
  have he : (fun x => a (x+t • e) - a x) = (fun x => a (x+t • e)) - a := rfl
  rw [positionSlope,he,gridPosition_sub b ξ F G (ha.comp_add_right _) ha]
  rw [gridEntry,smul_apply,inner_smul_right]
  change ((t⁻¹:ℝ):ℂ) * gridEntry b (_-_) i j = _
  rw [gridEntry_sub,gridPosition_entry,gridPosition_entry,hf]
  ring

theorem positionSlope_limit {a : Point d → ℂ} (ha : Integrable a) (e : Point d) :
    Tendsto (positionSlope b ξ F G a e) (𝓝[>] 0)
      (𝓝 (Complex.I • gridBracket b (gridPosition b ξ F G a)
        (fun i => ⟪e,physicalMomentum (ξ i)⟫_ℝ))) := by
  apply gridEntry_tendsto b
  intro i j
  simp_rw [positionSlope_entry b ξ F G ha]
  have ht := (translationPhase_slope e (ξ i-ξ j)).mul_const (gridEntry b (gridPosition b ξ F G a) i j)
  rw [gridMomentum_sub,mul_assoc] at ht
  conv_rhs =>
    arg 1
    rw [gridEntry,smul_apply,inner_smul_right]
    change Complex.I * gridEntry b (gridBracket b (gridPosition b ξ F G a) _) i j
    rw [gridEntry_bracket]
  exact ht

variable [FiniteDimensional ℂ H]

theorem gridPlateau_bracket (Ω : Opens (Point d)) (hf : volume (Ω : Set (Point d)) < ∞)
    {s : ℝ≥0} (hs : 0 < s) (ht : s ≤ 1/4) {e : Point d} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) :
    traceNorm (gridBracket b (gridPosition b ξ F G (plateauIndicator Ω s))
      (fun i => ⟪e,physicalMomentum (ξ i)⟫_ℝ)) ≤
      (16*r*surfaceVolume Ω hf + 8*r⁻¹ * heatDirectionEnergy (domainIndicator Ω hf) s e) *
      gridMassNorm F * gridMassNorm G := by
  have hi := integrable_plateauIndicator Ω hf s
  have hl := (traceNorm_continuous.tendsto _).comp (positionSlope_limit b ξ F G hi e)
  rw [traceNorm_smul (isTraceClass_of_finiteDimensional_domain _),Complex.norm_I,one_mul] at hl
  let E := heatDirectionEnergy (domainIndicator Ω hf) s e
  have hu : Tendsto (fun t : ℝ =>
      (16*r*surfaceVolume Ω hf + (16*t+8*r⁻¹)*E) * gridMassNorm F * gridMassNorm G)
      (𝓝[>] 0) (𝓝 ((16*r*surfaceVolume Ω hf + 8*r⁻¹*E) * gridMassNorm F * gridMassNorm G)) := by
    simpa only [mul_zero,zero_add] using
      (show Continuous (fun t : ℝ =>
        (16*r*surfaceVolume Ω hf + (16*t+8*r⁻¹)*E) * gridMassNorm F * gridMassNorm G)
        by fun_prop).continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  apply le_of_tendsto_of_tendsto hl hu
  filter_upwards [self_mem_nhdsWithin] with t ht'
  change 0 < t at ht'
  simp only [Function.comp_apply,positionSlope,traceNorm_smul
    (isTraceClass_of_finiteDimensional_domain _),Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr ht')]
  have h := gridPosition_trace b ξ F G
    (a:=fun x => plateauIndicator Ω s (x+t • e)-plateauIndicator Ω s x) ((hi.comp_add_right _).sub hi)
  refine (mul_le_mul_of_nonneg_left h (inv_pos.mpr ht').le).trans ?_
  rw [inv_mul_le_iff₀ ht',← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (plateau_translation_bound Ω hf hs ht he hr ht') (gridMassNorm_nonneg _)) (gridMassNorm_nonneg _)

end HighDimensionalNeumannPolya
