module

public import HighDimensionalNeumannPolya.SupportedDampedAngularProjectionTrace

/-!
Actual damped angular insertions against arbitrary finite radial paths.
Pure projection paths use the mixed q_tau two-kernel cancellation;
a damped factor in the complement supplies a second Hilbert--Schmidt
factor. Empty and multiplier-only complements have trace zero.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem radialDampedAngular_trace_zero_of_support (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (z w : CompactRadialProfile)
    (a : BoundedSymbol (Point d)) {v t : ℝ}
    (hz : PhysicalSupported (d := d) 0 t (z.physical v))
    (hw : PhysicalSupported (d := d) 0 t (w.physical v))
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass ((z.symbol v).operator volume *
      multiplierCommutator a (dampedPositionOperator Ω τ hτ) * (w.symbol v).operator volume) ∧
      operatorTrace ((z.symbol v).operator volume *
        multiplierCommutator a (dampedPositionOperator Ω τ hτ) * (w.symbol v).operator volume) = 0 := by
  apply shellSupported_dampedAngular_trace_zero Ω hfinite hτ t
  · intro ξ hξ
    exact z.symbol_frozenSupported hz ξ (by simpa only [frozenXSymbol_zero_eq_shellX] using hξ)
  · intro ξ hξ
    exact w.symbol_frozenSupported hw ξ (by simpa only [frozenXSymbol_zero_eq_shellX] using hξ)

theorem radialDampedProjectionEdge_average_trace_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (ε : ℝ≥0) (r : Point d) (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {u w : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w)
    (bu Du bw Dw : ℝ≥0)
    (hbu : ∀ x, |u x| ≤ bu) (hDu : ∀ x, |deriv u x| ≤ Du)
    (hbw : ∀ x, |w x| ≤ bw) (hDw : ∀ x, |deriv w x| ≤ Dw)
    {R v t T : ℝ}
    (hzu : ∀ x, x < -R → u x = 0) (hzw : ∀ x, x < -R → w x = 0)
    (hvt : v + R ≤ t) (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let m := radialWeightSymbol (d := d) u hu.continuous.measurable bu hbu v
    let n := radialWeightSymbol (d := d) w hw.continuous.measurable bw hbw v
    let Z := fun U : OrthogonalFrame d => m.operator volume *
      multiplierCommutator (frameAngularSymbol ε r a U) (dampedPositionOperator Ω τ hτ) *
        n.operator volume * positionProjection Ω
    (∀ U, IsTraceClass (Z U)) ∧
      Integrable (fun U => operatorTrace (Z U)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (Z U)‖ ∂frameAverage d) ≤
        ((bu : ℝ) * Real.sqrt (radialCommutatorHeatConstant bw Dw T) +
          (bw : ℝ) * Real.sqrt (radialCommutatorHeatConstant bu Du T)) *
            Real.sqrt (angularEdgeHeatConstant ε 0 L 1 1 T 3) *
              relativeHeatMass Ω hfinite / (2 * Real.sqrt d) := by
  let m := radialWeightSymbol (d := d) u hu.continuous.measurable bu hbu v
  let n := radialWeightSymbol (d := d) w hw.continuous.measurable bw hbw v
  let Cu : ℝ≥0 := ⟨Real.sqrt (radialCommutatorHeatConstant bu Du T), Real.sqrt_nonneg _⟩
  let Cw : ℝ≥0 := ⟨Real.sqrt (radialCommutatorHeatConstant bw Dw T), Real.sqrt_nonneg _⟩
  have hCu : (Cu : ℝ) ^ 2 = radialCommutatorHeatConstant bu Du T :=
    Real.sq_sqrt (radialCommutatorHeatConstant_nonneg bu Du T)
  have hCw : (Cw : ℝ) ^ 2 = radialCommutatorHeatConstant bw Dw T :=
    Real.sq_sqrt (radialCommutatorHeatConstant_nonneg bw Dw T)
  have hcm : hilbertSchmidtSq (positionCommutator Ω m) ≤
      ENNReal.ofReal ((Cu : ℝ) ^ 2 * relativeHeatMass Ω hfinite) := by
    rw [hCu]
    exact radialWeightSymbol_commutator_heat_le Ω hfinite hpos hd hu bu Du hbu hDu hzu hvt ht htT hp
  have hcn : hilbertSchmidtSq (positionCommutator Ω n) ≤
      ENNReal.ofReal ((Cw : ℝ) ^ 2 * relativeHeatMass Ω hfinite) := by
    rw [hCw]
    exact radialWeightSymbol_commutator_heat_le Ω hfinite hpos hd hw bw Dw hbw hDw hzw hvt ht htT hp
  exact supportedDampedProjectionEdge_average_trace_le Ω hfinite hpos hd ε r a ha hr
    ht htT hp hτ m n
    (radialWeightSymbol_supported hu.continuous.measurable bu hbu hzu hvt)
    (radialWeightSymbol_supported hw.continuous.measurable bw hbw hzw hvt) hcm hcn

def radialDampedAngularProjectionPathConstant (ε L : ℝ≥0) (T : ℝ)
    (us : List RadialProjectionPathFactor) (z w : CompactRadialProfile) : ℝ :=
  let ps := radialProjectionPathProfiles us
  let z' := CompactRadialProfile.withEndpoint ps z
  ((z'.bound : ℝ) * Real.sqrt (radialCommutatorHeatConstant w.bound w.derivativeBound T) +
    (w.bound : ℝ) * Real.sqrt (radialCommutatorHeatConstant z'.bound z'.derivativeBound T)) *
      Real.sqrt (angularEdgeHeatConstant ε 0 L 1 1 T 3) / 2 +
        radialCommutatorBudget T ps *
          Real.sqrt (angularEdgeHeatConstant ε 0 L z.bound w.bound T 3)

theorem radialDampedAngularProjectionPathConstant_nonneg (ε L : ℝ≥0) (T : ℝ)
    (us : List RadialProjectionPathFactor) (z w : CompactRadialProfile) :
    0 ≤ radialDampedAngularProjectionPathConstant ε L T us z w := by
  have hc : 0 ≤ radialCommutatorBudget T (radialProjectionPathProfiles us) := by
    rw [← (radialProjectionPath_budgets (d := 0) T 0 us).2]
    exact projectionPathCommutatorBudget_nonneg _
  unfold radialDampedAngularProjectionPathConstant
  positivity

theorem radialDampedAngular_projectionPath_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (us : List RadialProjectionPathFactor) (z w : CompactRadialProfile) {v t T : ℝ}
    (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hs : ∀ u ∈ radialProjectionPathProfiles us, v + u.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let Y := radialPathOperator Ω v τ hτ (us.map RadialProjectionPathFactor.toRadial)
    let E := fun U : OrthogonalFrame d => (z.symbol v).operator volume *
      multiplierCommutator (frameAngularSymbol ε r a U) (dampedPositionOperator Ω τ hτ) *
        (w.symbol v).operator volume
    (∀ U, IsTraceClass (E U * Y)) ∧
      Integrable (fun U => operatorTrace (E U * Y)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (E U * Y)‖ ∂frameAverage d) ≤
        radialDampedAngularProjectionPathConstant ε L T us z w *
          relativeHeatMass Ω hfinite / Real.sqrt d := by
  let P := positionProjection Ω
  let S := dampedPositionOperator Ω τ hτ
  let letters := us.map (fun u => u.toProjection (d := d) T v)
  let Y := projectionPathWord P letters
  let U₀ := projectionPathFreeProduct letters
  let m := z.symbol (d := d) v
  let n := w.symbol (d := d) v
  let ps := radialProjectionPathProfiles us
  let z' := CompactRadialProfile.withEndpoint ps z
  let m' := z'.symbol (d := d) v
  let E := fun U : OrthogonalFrame d => m.operator volume *
    multiplierCommutator (frameAngularSymbol ε r a U) S * n.operator volume
  have hEclass (U : OrthogonalFrame d) : IsTraceClass (E U) :=
    (radialDampedAngular_trace_zero_of_support Ω hfinite z w _
      (z.physical_supported hz) (w.physical_supported hw) hτ).1
  have hU₀m : U₀ * m.operator volume = m'.operator volume := by
    change projectionPathFreeProduct (us.map (fun u => u.toProjection (d := d) T v)) *
      (z.symbol v).operator volume =
        ((CompactRadialProfile.withEndpoint ps z).symbol v).operator volume
    rw [radialProjectionPath_freeProduct, radialProjectionWord_freeProduct]
    exact CompactRadialProfile.product_endpoint_operator v ps z
  have hword : Y = radialPathOperator Ω v τ hτ (us.map RadialProjectionPathFactor.toRadial) :=
    radialProjectionPath_word Ω T v hτ us
  rw [← hword]
  change (∀ U, IsTraceClass (E U * Y)) ∧
    Integrable (fun U => operatorTrace (E U * Y)) (frameAverage d) ∧ _
  refine ⟨fun U => (hEclass U).comp_right Y, ?_⟩
  cases hP : projectionPathHasProjection letters with
  | false =>
    have hz' := CompactRadialProfile.withEndpoint_supported (d := d) ps z hz
    have hzero (U : OrthogonalFrame d) : operatorTrace (E U * Y) = 0 := by
      have he := operatorTrace_cyclic (hEclass U) U₀
      change operatorTrace (U₀ * E U) = operatorTrace (E U * U₀) at he
      change operatorTrace (E U * projectionPathWord P letters) = 0
      rw [projectionPathWord_eq_free P letters hP]
      change operatorTrace (E U * U₀) = 0
      rw [← he]
      have he' : U₀ * E U = m'.operator volume *
          multiplierCommutator (frameAngularSymbol ε r a U) S * n.operator volume := by
        dsimp only [E]
        simp only [← mul_assoc, hU₀m]
      rw [he']
      exact (radialDampedAngular_trace_zero_of_support Ω hfinite z' w _ hz'
        (w.physical_supported hw) hτ).2
    change Integrable (fun U => operatorTrace (E U * Y)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (E U * Y)‖ ∂frameAverage d) ≤ _
    simp_rw [hzero, norm_zero]
    refine ⟨integrable_zero _ _ _, ?_⟩
    rw [integral_zero]
    exact div_nonneg (mul_nonneg (radialDampedAngularProjectionPathConstant_nonneg ε L T us z w)
      (relativeHeatMass_nonneg Ω hfinite hpos hd)) (Real.sqrt_nonneg _)
  | true =>
    let R := Y - P * U₀
    let Z := fun U : OrthogonalFrame d => m'.operator volume *
      multiplierCommutator (frameAngularSymbol ε r a U) S * n.operator volume * P
    have hc := radialProjectionPath_controlled Ω hfinite hpos hd us hs ht htT hp
    have hred := projectionPathDefect_estimates P (positionProjection_idempotent Ω)
      (norm_positionProjection_le Ω) letters hc hP
    have hR : IsHilbertSchmidt R := hred.1
    have hnR : hilbertSchmidtNorm R ≤
        radialCommutatorBudget T ps * Real.sqrt (relativeHeatMass Ω hfinite) := by
      have hn := hred.2
      rw [(radialProjectionPath_budgets (d := d) T v us).2] at hn
      exact hn
    have hC : 0 ≤ radialCommutatorBudget T ps := by
      rw [← (radialProjectionPath_budgets (d := d) T v us).2]
      exact projectionPathCommutatorBudget_nonneg _
    have hpair := radialDampedAngular_pairing_trace_le Ω hfinite hpos hd ε r a ha hr
      z w hz hw ht htT hp hτ R hR hC hnR
    have hE (U : OrthogonalFrame d) : IsHilbertSchmidt (E U) :=
      radialDampedAngular_isHilbertSchmidt Ω hfinite hpos hd _ z w hz hw ht htT hp hτ
    have hcollapsed (U : OrthogonalFrame d) :
        operatorTrace (E U * (P * U₀)) = operatorTrace (Z U) := by
      have he := operatorTrace_cyclic ((hEclass U).comp_right P) U₀
      calc
        _ = operatorTrace (U₀ * (E U * P)) := by
          simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using he.symm
        _ = _ := by
          congr 1
          dsimp only [E, Z]
          simp only [← mul_assoc, hU₀m]
    let R₀ : ℝ := max (z.radius : ℝ) (w.radius : ℝ)
    have hR₀ : v + R₀ ≤ t := by
      dsimp only [R₀]
      rw [add_max]
      exact max_le hz hw
    have hzz : ∀ x : ℝ, x < -R₀ → z'.profile x = 0 := by
      intro x hx
      have hzR : (z.radius : ℝ) ≤ R₀ := le_max_left _ _
      rw [← CompactRadialProfile.withEndpoint_profile,
        z.zero_below x (by linarith only [hx, hzR]), mul_zero]
    have hww : ∀ x : ℝ, x < -R₀ → w.profile x = 0 := by
      intro x hx
      have hwR : (w.radius : ℝ) ≤ R₀ := le_max_right _ _
      exact w.zero_below x (by linarith only [hx, hwR])
    have hedge := radialDampedProjectionEdge_average_trace_le Ω hfinite hpos hd ε r a ha hr
      (z'.smooth.of_le (by norm_num)) (w.smooth.of_le (by norm_num))
      z'.bound z'.derivativeBound w.bound w.derivativeBound
      z'.abs_le_bound z'.abs_deriv_le_bound w.abs_le_bound w.abs_deriv_le_bound
      hzz hww hR₀ ht htT hp hτ
    change (∀ U, IsTraceClass (Z U)) ∧
      Integrable (fun U => operatorTrace (Z U)) (frameAverage d) ∧ _ at hedge
    have hcyclic (U : OrthogonalFrame d) :
        operatorTrace (E U * R) = operatorTrace (R * E U) :=
      operatorTrace_hilbertSchmidt_mul_cyclic (hE U) hR
    have hiR : Integrable (fun U => operatorTrace (E U * R)) (frameAverage d) :=
      hpair.2.1.congr (Filter.Eventually.of_forall fun U => (hcyclic U).symm)
    have hsplit (U : OrthogonalFrame d) :
        operatorTrace (E U * Y) = operatorTrace (Z U) + operatorTrace (E U * R) := by
      have he : E U * Y = E U * (P * U₀) + E U * R := by
        dsimp only [R]
        rw [mul_sub]
        abel
      have hcl : IsTraceClass (E U * (P * U₀)) := (hEclass U).comp_right _
      rw [he, operatorTrace_add hcl (hilbertSchmidt_mul_isTraceClass (hE U) hR), hcollapsed]
    have hi : Integrable (fun U => operatorTrace (E U * Y)) (frameAverage d) :=
      (hedge.2.1.add hiR).congr (Filter.Eventually.of_forall fun U => (hsplit U).symm)
    refine ⟨hi, ?_⟩
    have hpoint : ∀ᵐ U ∂frameAverage d, ‖operatorTrace (E U * Y)‖ ≤
        ‖operatorTrace (Z U)‖ + ‖operatorTrace (E U * R)‖ :=
      Filter.Eventually.of_forall fun U => by rw [hsplit]; exact norm_add_le _ _
    have hn := integral_mono_ae hi.norm (hedge.2.1.norm.add hiR.norm) hpoint
    simp only [Pi.add_apply] at hn
    rw [integral_add hedge.2.1.norm hiR.norm] at hn
    simp_rw [hcyclic] at hn
    apply hn.trans ((add_le_add hedge.2.2 hpair.2.2).trans_eq ?_)
    dsimp only [radialDampedAngularProjectionPathConstant, ps, z']
    ring

def radialDampedAngularComplementaryPathConstant (ε L : ℝ≥0) (T : ℝ) (τ : ℝ≥0)
    (z w : CompactRadialProfile) (us : List RadialPathFactor) : ℝ :=
  match radialPathFirstDamped us with
  | none => radialDampedAngularProjectionPathConstant ε L T (radialPathProjectionPart us) z w
  | some s =>
    (radialPathBudget τ s.before * radialPathBudget τ s.after *
      Real.sqrt (radialDampedSquareConstant T s.left s.right)) *
        Real.sqrt (angularEdgeHeatConstant ε 0 L z.bound w.bound T 3)

theorem radialDampedAngular_complementaryPath_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (us : List RadialPathFactor) (z w : CompactRadialProfile) {v t T : ℝ}
    (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hs : ∀ u ∈ us, u.Enclosed v t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let Y := radialPathOperator Ω v τ hτ us
    let E := fun U : OrthogonalFrame d => (z.symbol v).operator volume *
      multiplierCommutator (frameAngularSymbol ε r a U) (dampedPositionOperator Ω τ hτ) *
        (w.symbol v).operator volume
    (∀ U, IsTraceClass (E U * Y)) ∧
      Integrable (fun U => operatorTrace (E U * Y)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (E U * Y)‖ ∂frameAverage d) ≤
        radialDampedAngularComplementaryPathConstant ε L T τ z w us *
          relativeHeatMass Ω hfinite / Real.sqrt d := by
  let E := fun U : OrthogonalFrame d => (z.symbol v).operator volume *
    multiplierCommutator (frameAngularSymbol ε r a U) (dampedPositionOperator Ω τ hτ) *
      (w.symbol v).operator volume
  have hE (U : OrthogonalFrame d) : IsTraceClass (E U) :=
    (radialDampedAngular_trace_zero_of_support Ω hfinite z w _
      (z.physical_supported hz) (w.physical_supported hw) hτ).1
  cases he : radialPathFirstDamped us with
  | none =>
    dsimp only
    rw [radialDampedAngularComplementaryPathConstant, he, radialPathOperator_noDamped Ω v hτ us he]
    exact radialDampedAngular_projectionPath_trace_le Ω hfinite hpos hd ε r a ha hr
      (radialPathProjectionPart us) z w hz hw (radialPathProjectionPart_enclosed us hs) ht htT hp hτ
  | some s =>
    have hmem : .damped s.left s.right ∈ us := by
      rw [radialPathFirstDamped_spec us s he]
      exact List.mem_append_right _ List.mem_cons_self
    have hs' : v + s.left.radius ≤ t ∧ v + s.right.radius ≤ t := hs _ hmem
    have hJ := radialDamped_path_hilbertSchmidt_le Ω hfinite hpos hd s.left s.right s.before s.after
      hs'.1 hs'.2 ht htT hp hτ
    have h := radialDampedAngular_pairing_trace_le Ω hfinite hpos hd ε r a ha hr
      z w hz hw ht htT hp hτ _ hJ.1
      (mul_nonneg (mul_nonneg (radialPathBudget_nonneg τ s.before)
        (radialPathBudget_nonneg τ s.after)) (Real.sqrt_nonneg _)) hJ.2
    have hcyclic (U : OrthogonalFrame d) :
        operatorTrace (E U * radialPathOperator Ω v τ hτ us) =
          operatorTrace (radialPathOperator Ω v τ hτ us * E U) :=
      (operatorTrace_cyclic (hE U) _).symm
    have hi : Integrable (fun U => operatorTrace (E U * radialPathOperator Ω v τ hτ us))
        (frameAverage d) := by
      rw [radialPathOperator_firstDamped Ω v hτ us s he]
      exact h.2.1.congr (Filter.Eventually.of_forall fun U => operatorTrace_cyclic (hE U) _)
    refine ⟨fun U => (hE U).comp_right _, hi, ?_⟩
    change (∫ U, ‖operatorTrace (E U * radialPathOperator Ω v τ hτ us)‖ ∂frameAverage d) ≤ _
    simp_rw [hcyclic]
    rw [radialDampedAngularComplementaryPathConstant, he, radialPathOperator_firstDamped Ω v hτ us s he]
    exact h.2.2

theorem radialDampedAngular_cyclicPath_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (us vs : List RadialPathFactor) (z w : CompactRadialProfile) {v t T : ℝ}
    (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hus : ∀ u ∈ us, u.Enclosed v t) (hvs : ∀ u ∈ vs, u.Enclosed v t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let Y := radialPathOperator Ω v τ hτ us
    let Z := radialPathOperator Ω v τ hτ vs
    let E := fun U : OrthogonalFrame d => (z.symbol v).operator volume *
      multiplierCommutator (frameAngularSymbol ε r a U) (dampedPositionOperator Ω τ hτ) *
        (w.symbol v).operator volume
    (∀ U, IsTraceClass (Y * E U * Z)) ∧
      Integrable (fun U => operatorTrace (Y * E U * Z)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (Y * E U * Z)‖ ∂frameAverage d) ≤
        radialDampedAngularComplementaryPathConstant ε L T τ z w (vs ++ us) *
          relativeHeatMass Ω hfinite / Real.sqrt d := by
  let Y := radialPathOperator Ω v τ hτ us
  let Z := radialPathOperator Ω v τ hτ vs
  let E := fun U : OrthogonalFrame d => (z.symbol v).operator volume *
    multiplierCommutator (frameAngularSymbol ε r a U) (dampedPositionOperator Ω τ hτ) *
      (w.symbol v).operator volume
  have hs : ∀ u ∈ vs ++ us, u.Enclosed v t := by
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hvs u hu
    · exact hus u hu
  have h := radialDampedAngular_complementaryPath_trace_le Ω hfinite hpos hd ε r a ha hr
    (vs ++ us) z w hz hw hs ht htT hp hτ
  have hE (U : OrthogonalFrame d) : IsTraceClass (E U) :=
    (radialDampedAngular_trace_zero_of_support Ω hfinite z w _
      (z.physical_supported hz) (w.physical_supported hw) hτ).1
  have hc (U : OrthogonalFrame d) :
      operatorTrace (Y * E U * Z) = operatorTrace (E U * radialPathOperator Ω v τ hτ (vs ++ us)) := by
    rw [(operatorTrace_cyclic_insertion (hE U) Y Z).2, radialPathOperator_append]
  refine ⟨fun U => (operatorTrace_cyclic_insertion (hE U) Y Z).1, ?_, ?_⟩
  · exact h.2.1.congr (Filter.Eventually.of_forall fun U => (hc U).symm)
  · change (∫ U, ‖operatorTrace (Y * E U * Z)‖ ∂frameAverage d) ≤ _
    simp_rw [hc]
    exact h.2.2

theorem uniform_radialDampedAngular_cyclicPaths {T : ℝ} :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ v : ℝ,
          ∀ us vs : List RadialPathFactor, ∀ z w : CompactRadialProfile,
            v + z.radius ≤ t → v + w.radius ≤ t →
              (∀ u ∈ us, u.Enclosed v t) → (∀ u ∈ vs, u.Enclosed v t) →
                ∀ ε : ℝ≥0, ∀ r : Point d,
                  ∀ a : BoundedContinuousFunction (ℝ × ℝ) ℝ, ∀ L : ℝ≥0,
                    LipschitzWith L a → (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                      ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                        let Y := radialPathOperator Ω v τ hτ us
                        let Z := radialPathOperator Ω v τ hτ vs
                        let E := fun U : OrthogonalFrame d => (z.symbol v).operator volume *
                          multiplierCommutator (frameAngularSymbol ε r a U)
                            (dampedPositionOperator Ω τ hτ) * (w.symbol v).operator volume
                        (∀ U, IsTraceClass (Y * E U * Z)) ∧
                          Integrable (fun U => operatorTrace (Y * E U * Z)) (frameAverage d) ∧
                          (∫ U, ‖operatorTrace (Y * E U * Z)‖ ∂frameAverage d) ≤
                            radialDampedAngularComplementaryPathConstant ε L T τ z w (vs ++ us) *
                              relativeHeatMass Ω hfinite / Real.sqrt d := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * T)
  refine ⟨max D 4, ?_⟩
  intro d hd Ω hfinite hpos t ht htT v us vs z w hz hw hus hvs ε r a L ha hr τ hτ
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hp : 2 * |t| ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    linarith only [hD, hDd, htT]
  exact radialDampedAngular_cyclicPath_trace_le Ω hfinite hpos hd4 ε r a ha hr
    us vs z w hz hw hus hvs ht htT hp hτ

end HighDimensionalNeumannPolya
