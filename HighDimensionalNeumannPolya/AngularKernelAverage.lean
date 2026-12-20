module

public import HighDimensionalNeumannPolya.AngularFrameDisplacement
public import HighDimensionalNeumannPolya.SymbolKernelRows
public import HighDimensionalNeumannPolya.SupportedKernelHeat

/-!
Haar averaging of a literal angular commutator kernel. The same frame
acts at both endpoints. Tonelli transfers the source's angular second
moment to the intrinsic Hilbert--Schmidt square of a bounded operator,
without defining that square by a kernel integral.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def frameAngularValue (ε : ℝ≥0) (r : Point d) (a : ℝ × ℝ → ℝ)
    (U : OrthogonalFrame d) (ξ : Point d) : ℝ :=
  angularProfile ε r a (frameIsometry U (physicalMomentum ξ))

theorem continuous_frameAngularValue (ε : ℝ≥0) (r : Point d)
    {a : ℝ × ℝ → ℝ} (ha : Continuous a) :
    Continuous (fun z : OrthogonalFrame d × Point d =>
      frameAngularValue ε r a z.1 z.2) := by
  apply (continuous_angularProfile ε r ha).comp
  change Continuous (fun z : OrthogonalFrame d × Point d =>
    (z.1 : Point d →L[ℝ] Point d) (physicalMomentum z.2))
  exact continuous_fst.subtype_val.clm_apply
    (show Continuous (fun z : OrthogonalFrame d × Point d => physicalMomentum z.2) by
      unfold physicalMomentum
      fun_prop)

def frameAngularSymbol (ε : ℝ≥0) (r : Point d) (a : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (U : OrthogonalFrame d) : BoundedSymbol (Point d) where
  symbol ξ := frameAngularValue ε r a U ξ
  measurable := Complex.continuous_ofReal.measurable.comp
    (((continuous_frameAngularValue ε r a.continuous).comp
      (continuous_const.prodMk continuous_id)).measurable)
  bound := ⟨‖a‖, norm_nonneg a⟩
  norm_le ξ := by
    rw [Complex.norm_real]
    change ‖a (angularParameters ε r (frameIsometry U (physicalMomentum ξ)))‖ ≤ ‖a‖
    exact a.norm_coe_le_norm _

theorem integral_frameAngularValue_sub_sq_le (hd : 0 < d)
    (ε : ℝ≥0) (r ξ η : Point d) {a : ℝ × ℝ → ℝ} {K : ℝ≥0}
    (ha : LipschitzWith K a)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    (∫ U, (frameAngularValue ε r a U ξ - frameAngularValue ε r a U η) ^ 2
      ∂frameAverage d) ≤
        (3208 * (K : ℝ) ^ 2 * (ε : ℝ) ^ 2 / d) * momentumLength (η - ξ) ^ 2 := by
  have he : physicalMomentum ξ - physicalMomentum η = physicalMomentum (ξ - η) := by
    unfold physicalMomentum
    simp only [smul_sub]
  have hm : momentumLength (ξ - η) = momentumLength (η - ξ) := by
    unfold momentumLength
    rw [norm_sub_rev]
  simpa only [frameAngularValue, he, norm_physicalMomentum_eq_length,
    hm, div_mul_eq_mul_div] using
    integral_frame_angularProfile_source_sub_sq_le hd ε r
      (physicalMomentum ξ) (physicalMomentum η) ha hr

theorem lintegral_frameAngularValue_weighted_sub_sq_le (hd : 0 < d)
    (ε : ℝ≥0) (r : Point d) {a : ℝ × ℝ → ℝ} {K : ℝ≥0}
    (ha : LipschitzWith K a)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (w : Point d × Point d → ℝ) (hw : Measurable w) (hwn : ∀ z, 0 ≤ w z) :
    (∫⁻ U, ∫⁻ z : Point d × Point d,
      ENNReal.ofReal (w z *
        (frameAngularValue ε r a U z.1 - frameAngularValue ε r a U z.2) ^ 2)
      ∂volume.prod volume ∂frameAverage d) ≤
        ENNReal.ofReal (3208 * (K : ℝ) ^ 2 * (ε : ℝ) ^ 2 / d) *
          ∫⁻ z : Point d × Point d,
            ENNReal.ofReal (w z * momentumLength (z.2 - z.1) ^ 2) ∂volume.prod volume := by
  have hac : Continuous a := ha.continuous
  have hjoint : Continuous (fun z : OrthogonalFrame d × Point d =>
      frameAngularValue ε r a z.1 z.2) :=
    continuous_frameAngularValue (d := d) ε r (a := a) hac
  have hpξ : Continuous (fun z : OrthogonalFrame d × (Point d × Point d) =>
      (z.1, z.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hpη : Continuous (fun z : OrthogonalFrame d × (Point d × Point d) =>
      (z.1, z.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hξ : Continuous (fun z : OrthogonalFrame d × (Point d × Point d) =>
      frameAngularValue ε r a z.1 z.2.1) :=
    Continuous.comp (f := fun z : OrthogonalFrame d × (Point d × Point d) => (z.1, z.2.1))
      (g := fun z : OrthogonalFrame d × Point d => frameAngularValue ε r a z.1 z.2) hjoint hpξ
  have hη : Continuous (fun z : OrthogonalFrame d × (Point d × Point d) =>
      frameAngularValue ε r a z.1 z.2.2) :=
    Continuous.comp (f := fun z : OrthogonalFrame d × (Point d × Point d) => (z.1, z.2.2))
      (g := fun z : OrthogonalFrame d × Point d => frameAngularValue ε r a z.1 z.2) hjoint hpη
  have hm : Measurable (fun z : OrthogonalFrame d × (Point d × Point d) =>
      ENNReal.ofReal (w z.2 *
        (frameAngularValue ε r a z.1 z.2.1 -
          frameAngularValue ε r a z.1 z.2.2) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((hw.comp measurable_snd).mul ((hξ.sub hη).pow 2).measurable)
  rw [lintegral_lintegral_swap hm.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  have hξU : Continuous (fun U : OrthogonalFrame d => frameAngularValue ε r a U z.1) :=
    Continuous.comp (f := fun U : OrthogonalFrame d => (U, z.1))
      (g := fun z : OrthogonalFrame d × Point d => frameAngularValue ε r a z.1 z.2)
      hjoint (continuous_id.prodMk continuous_const)
  have hηU : Continuous (fun U : OrthogonalFrame d => frameAngularValue ε r a U z.2) :=
    Continuous.comp (f := fun U : OrthogonalFrame d => (U, z.2))
      (g := fun z : OrthogonalFrame d × Point d => frameAngularValue ε r a z.1 z.2)
      hjoint (continuous_id.prodMk continuous_const)
  have hi : Integrable (fun U : OrthogonalFrame d =>
      (frameAngularValue ε r a U z.1 - frameAngularValue ε r a U z.2) ^ 2)
      (frameAverage d) :=
    integrable_frame_continuous ((hξU.sub hηU).pow 2)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul (w z))
    (Filter.Eventually.of_forall fun _ => mul_nonneg (hwn z) (sq_nonneg _)),
    integral_const_mul, ← ENNReal.ofReal_mul (by positivity : 0 ≤
      3208 * (K : ℝ) ^ 2 * (ε : ℝ) ^ 2 / d)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left
    (integral_frameAngularValue_sub_sq_le hd ε r z.1 z.2 ha hr) (hwn z)).trans_eq (by ring)

theorem averaged_angularCommutator_hilbertSchmidtSq_le (hd : 0 < d)
    (ε : ℝ≥0) (r : Point d) (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (l u : BoundedSymbol (Point d)) (A : FreeL2 d →L[ℂ] FreeL2 d)
    (row : Point d → FreeL2 d) (k : Point d → Point d → ℂ)
    (hrow : ∀ f, A f =ᵐ[volume] fun ξ => ⟪row ξ, f⟫_ℂ)
    (hk : ∀ ξ, row ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (k ξ η))
    (hkm : Measurable (fun z : Point d × Point d => k z.1 z.2)) :
    (∫⁻ U, hilbertSchmidtSq ((l.operator volume).comp
      ((multiplierCommutator (frameAngularSymbol ε r a U) A).comp
        (u.operator volume))) ∂frameAverage d) ≤
      ENNReal.ofReal (3208 * (L : ℝ) ^ 2 * (ε : ℝ) ^ 2 / d) *
        ∫⁻ ξ : Point d, ∫⁻ η : Point d, ENNReal.ofReal
          (‖l.symbol ξ‖ ^ 2 * ‖u.symbol η‖ ^ 2 * ‖k ξ η‖ ^ 2 *
            momentumLength (η - ξ) ^ 2) := by
  let w (z : Point d × Point d) :=
    ‖l.symbol z.1‖ ^ 2 * ‖u.symbol z.2‖ ^ 2 * ‖k z.1 z.2‖ ^ 2
  have hw : Measurable w :=
    (((l.measurable.comp measurable_fst).norm.pow_const 2).mul
      ((u.measurable.comp measurable_snd).norm.pow_const 2)).mul (hkm.norm.pow_const 2)
  have hwn : ∀ z, 0 ≤ w z := fun _ => by dsimp only [w]; positivity
  have he (U : OrthogonalFrame d) :
      hilbertSchmidtSq ((l.operator volume).comp
        ((multiplierCommutator (frameAngularSymbol ε r a U) A).comp
          (u.operator volume))) =
        ∫⁻ z : Point d × Point d, ENNReal.ofReal (w z *
          (frameAngularValue ε r a U z.1 - frameAngularValue ε r a U z.2) ^ 2)
            ∂volume.prod volume := by
    rw [multiplierSandwich_hilbertSchmidtSq_eq l u _
      (multiplierCommutatorRow (frameAngularSymbol ε r a U) row) _
      (multiplierCommutator_rows _ A row hrow)
      (multiplierCommutatorRow_coeFn _ row k hk)]
    have hm : Measurable (fun z : Point d × Point d =>
        ENNReal.ofReal (w z *
          (frameAngularValue ε r a U z.1 - frameAngularValue ε r a U z.2) ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hw.mul
        ((((continuous_frameAngularValue ε r a.continuous).comp
          (continuous_const.prodMk continuous_fst)).sub
        ((continuous_frameAngularValue ε r a.continuous).comp
          (continuous_const.prodMk continuous_snd))).pow 2).measurable)
    rw [lintegral_prod _ hm.aemeasurable]
    apply lintegral_congr
    intro ξ
    apply lintegral_congr
    intro η
    congr 1
    simp only [frameAngularSymbol, norm_mul, mul_pow, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, w]
    ring
  simp_rw [he]
  have h := lintegral_frameAngularValue_weighted_sub_sq_le hd ε r ha hr w hw hwn
  have hm : Measurable (fun z : Point d × Point d =>
      ENNReal.ofReal (w z * momentumLength (z.2 - z.1) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      (hw.mul ((continuous_momentumLength.comp (continuous_snd.sub continuous_fst)).pow 2).measurable)
  simpa only [lintegral_prod _ hm.aemeasurable, w] using h

end HighDimensionalNeumannPolya
