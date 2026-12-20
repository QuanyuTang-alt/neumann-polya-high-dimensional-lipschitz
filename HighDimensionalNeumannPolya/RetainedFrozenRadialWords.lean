module

public import HighDimensionalNeumannPolya.FrozenRetainedRadialIdentification
public import HighDimensionalNeumannPolya.SourceRadialScalarTransport
public import HighDimensionalNeumannPolya.OriginalPolynomialGaussianError

/-!
The entire original frozen retained word is a scalar multiple of one
original radial word with shift t + g(y). The scalar retains every
angular cutoff and inverse-denominator power.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {α : Type*} {d : ℕ}

theorem scalarSourceWordOperator_realScale_radial (Ω : Opens (Point d))
    (v : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (xs : List α)
    (u : α → CompactRadialProfile) (k : α → RadialKernelKind) (c : α → ℝ) :
    scalarSourceWordOperator Ω τ hτ xs
      (fun x => boundedSymbolRealScale (c x) ((u x).symbol v)) k =
      (xs.map (fun x => (c x : ℂ))).prod •
        sourceRadialWordOperator Ω v τ hτ (xs.map (fun x => ⟨u x, k x⟩)) := by
  induction xs with
  | nil =>
    change (1 : FreeL2 d →L[ℂ] FreeL2 d) = (1 : ℂ) • 1
    exact (one_smul ℂ _).symm
  | cons x xs ih =>
    change ((boundedSymbolRealScale (c x) ((u x).symbol v)).operator volume *
      (k x).operator Ω τ hτ) * scalarSourceWordOperator Ω τ hτ xs _ _ = _
    rw [boundedSymbolRealScale_operator, ih, smul_mul_assoc, smul_mul_smul_comm]
    rfl

theorem scalarSourceFreeValue_realScale_radial (v : ℝ) (xs : List α)
    (u : α → CompactRadialProfile) (k : α → RadialKernelKind) (c : α → ℝ) (ξ : Point d) :
    scalarSourceFreeValue xs (fun x => boundedSymbolRealScale (c x) ((u x).symbol v)) ξ =
      (xs.map (fun x => (c x : ℂ))).prod *
        scalarRadialWord v (xs.map (fun x => ⟨u x, k x⟩)) ξ := by
  simp only [scalarSourceFreeValue, boundedSymbolRealScale, scalarRadialWord,
    List.map_map, Function.comp_def]
  exact List.prod_map_mul

theorem scalarSourceRelativeTrace_realScale_radial (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (v : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (xs : List α) (hn : 2 ≤ xs.length)
    (u : α → CompactRadialProfile) (k : α → RadialKernelKind) (c : α → ℝ) :
    scalarSourceRelativeTrace Ω τ hτ xs
      (fun x => boundedSymbolRealScale (c x) ((u x).symbol v)) k =
      (xs.map (fun x => (c x : ℂ))).prod *
        sourceRadialListRelativeTrace Ω v τ hτ (xs.map (fun x => ⟨u x, k x⟩)) := by
  have hlen : 2 ≤ (xs.map (fun x => (⟨u x, k x⟩ : SourceRadialLetter))).length := by
    rw [List.length_map]
    exact hn
  have hclass := sourceRadialWord_isTraceClass_of_length Ω hfinite v hτ _ hlen
  unfold scalarSourceRelativeTrace
  rw [scalarSourceWordOperator_realScale_radial, operatorTrace_smul hclass]
  simp_rw [scalarSourceFreeValue_realScale_radial v xs u k c]
  rw [integral_const_mul]
  unfold sourceRadialListRelativeTrace sourceRadialFreeCoefficient
  simp only [List.map_map, Function.comp_def]
  ring

structure RetainedRadialCoefficient where
  powers : FixedProductRetainedPowers
  positiveCutoff : 0 < powers.q
  kind : RadialKernelKind

def RetainedRadialCoefficient.frameCoefficient (s : RetainedRadialCoefficient)
    (ε : ℝ≥0) (R T G : ℝ) : RetainedFrameCoefficient :=
  ⟨R, s.powers, retainedRadialEnvelope R T G, retainedAngularEnvelope G,
    retainedParameterEnvelope ε T, s.kind⟩

def RetainedRadialCoefficient.radialLetter (s : RetainedRadialCoefficient)
    {a : ℝ} (ha : 0 < a) (R : ℝ) : SourceRadialLetter :=
  ⟨rawRetainedRadialProfile ha R s.powers s.positiveCutoff, s.kind⟩

def retainedGWordCoefficient (ε : ℝ≥0) (t G : ℝ) (r y : Point d)
    (xs : List RetainedRadialCoefficient) : ℂ :=
  (xs.map (fun s => (frozenRetainedRadialCoefficient ε t G r y s.powers : ℂ))).prod

theorem retainedFrozenGWord_eq_shiftedRadial (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    {R T G t : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) (hG : 0 ≤ G)
    (hδt : δ ≤ t) (htT : t ≤ T) (r y : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (xs : List RetainedRadialCoefficient) (hn : 2 ≤ xs.length) :
    scalarSourceRelativeTrace Ω τ hτ
      (xs.map (fun s => s.frameCoefficient ε R T G))
      (fun s => s.frozenOriginalSymbol ε ha hδ t r y) RetainedFrameCoefficient.kind =
      retainedGWordCoefficient ε t G r y xs *
        sourceRadialListRelativeTrace Ω (t + physicalRegularization ε y) τ hτ
          (xs.map (fun s => s.radialLetter ha R)) := by
  rw [scalarSourceRelativeTrace_map]
  change scalarSourceRelativeTrace Ω τ hτ xs
    (fun s => (s.frameCoefficient ε R T G).frozenOriginalSymbol ε ha hδ t r y)
    (fun s => s.kind) = _
  have he :
      scalarSourceRelativeTrace Ω τ hτ xs
        (fun s => (s.frameCoefficient ε R T G).frozenOriginalSymbol ε ha hδ t r y)
        (fun s => s.kind) =
      scalarSourceRelativeTrace Ω τ hτ xs
        (fun s => boundedSymbolRealScale (frozenRetainedRadialCoefficient ε t G r y s.powers)
          ((rawRetainedRadialProfile ha R s.powers s.positiveCutoff).symbol
            (t + physicalRegularization ε y))) (fun s => s.kind) := by
    apply scalarSourceRelativeTrace_symbols_congr
    intro s _ ξ
    exact frozenRetainedOriginalSymbol_eq_shiftedRadial ε ha hδ hR hT hG hδt htT
      r y hr s.powers s.positiveCutoff ξ
  rw [he, scalarSourceRelativeTrace_realScale_radial Ω hfinite _ τ hτ xs hn]
  rfl

theorem frozenRetainedRadialCoefficient_abs_le (ε : ℝ≥0) {δ t : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (G : ℝ) (r y : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (z : FixedProductRetainedPowers) :
    |frozenRetainedRadialCoefficient ε t G r y z| ≤ δ⁻¹ ^ z.powers.j := by
  have hD := gaussianFrozenDenominator_ge ε hδt r hr y
  have hDpos := hδ.trans_le hD
  have hb : |retainedGBump G (physicalRegularization ε y)| ≤ 1 := by
    rw [retainedGBump, abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    exact sub_le_self _ (Real.smoothTransition.nonneg _)
  have hi : (gaussianFrozenDenominator ε t r y)⁻¹ ≤ δ⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hδ hD
  have hp := pow_le_pow_left₀ (inv_nonneg.mpr hDpos.le) hi z.powers.j
  rw [frozenRetainedRadialCoefficient, abs_mul, inversePowerProfile,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hDpos.le) _)]
  exact (mul_le_mul hb hp (pow_nonneg (inv_nonneg.mpr hDpos.le) _) (by norm_num)).trans_eq
    (one_mul _)

def retainedGWordCoefficientBound (δ : ℝ) (xs : List RetainedRadialCoefficient) : ℝ :=
  (xs.map (fun s => δ⁻¹ ^ s.powers.powers.j)).prod

theorem retainedGWordCoefficientBound_nonneg {δ : ℝ} (hδ : 0 < δ)
    (xs : List RetainedRadialCoefficient) : 0 ≤ retainedGWordCoefficientBound δ xs := by
  induction xs with
  | nil => exact zero_le_one
  | cons x xs ih => exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) _) ih

theorem retainedGWordCoefficient_norm_le (ε : ℝ≥0) {δ t : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (G : ℝ) (r y : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (xs : List RetainedRadialCoefficient) :
    ‖retainedGWordCoefficient ε t G r y xs‖ ≤ retainedGWordCoefficientBound δ xs := by
  induction xs with
  | nil => exact (norm_one (α := ℂ)).le
  | cons x xs ih =>
    change ‖(frozenRetainedRadialCoefficient ε t G r y x.powers : ℂ) *
      retainedGWordCoefficient ε t G r y xs‖ ≤
        δ⁻¹ ^ x.powers.powers.j * retainedGWordCoefficientBound δ xs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (frozenRetainedRadialCoefficient_abs_le ε hδ hδt G r y hr x.powers) ih
      (norm_nonneg _) (pow_nonneg (inv_nonneg.mpr hδ.le) _)

theorem continuous_retainedGWordCoefficient (ε : ℝ≥0) {δ t : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (G : ℝ) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (xs : List RetainedRadialCoefficient) :
    Continuous (fun y : Point d => retainedGWordCoefficient ε t G r y xs) := by
  induction xs with
  | nil => exact continuous_const
  | cons x xs ih =>
    apply Continuous.mul ?_ ih
    apply Complex.continuous_ofReal.comp
    apply Continuous.mul
    · exact continuous_const.sub (Real.smoothTransition.continuous.comp
        ((contDiff_physicalRegularization ε (n := 1)).continuous.sub continuous_const))
    · exact ((continuous_gaussianFrozenDenominator ε t r).inv₀
        (fun y => (hδ.trans_le (gaussianFrozenDenominator_ge ε hδt r hr y)).ne')).pow _

end HighDimensionalNeumannPolya
