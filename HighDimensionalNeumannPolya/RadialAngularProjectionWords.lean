module

public import HighDimensionalNeumannPolya.RadialAngularPairing

/-!
Angular edge insertions with arbitrary complementary projection words.
Collapse the actual path in Hilbert--Schmidt norm, then symmetrize its
remaining two-projection trace. Both summands are integrable.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem positionAngular_supported_isHilbertSchmidt (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (m n a : BoundedSymbol (Point d))
    (him : Integrable (fun ξ => ‖m.symbol ξ‖ ^ 2)) :
    IsHilbertSchmidt (m.operator volume *
      multiplierCommutator a (positionProjection Ω) * n.operator volume) := by
  let P := positionProjection Ω
  have hMP := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite m him
  have he : m.operator volume * multiplierCommutator a P * n.operator volume =
      a.operator volume * (m.operator volume * P) * n.operator volume -
        (m.operator volume * P) * (a.operator volume * n.operator volume) := by
    unfold multiplierCommutator
    simp only [← ContinuousLinearMap.mul_def]
    rw [mul_sub, sub_mul, ← mul_assoc (m.operator volume) (a.operator volume),
      boundedSymbol_operator_mul_comm volume m a]
    simp only [mul_assoc]
  rw [he]
  exact ((hMP.comp_left (a.operator volume)).comp_right (n.operator volume)).sub
    (hMP.comp_right (a.operator volume * n.operator volume))

def radialAngularProjectionWordConstant (ε L : ℝ≥0) (T : ℝ)
    (us : List CompactRadialProfile) (z w : CompactRadialProfile) : ℝ :=
  let z' := CompactRadialProfile.withEndpoint us z
  ((z'.bound : ℝ) * Real.sqrt (radialCommutatorHeatConstant w.bound w.derivativeBound T) +
    (w.bound : ℝ) * Real.sqrt (radialCommutatorHeatConstant z'.bound z'.derivativeBound T)) *
      Real.sqrt (angularEdgeHeatConstant ε 0 L 1 1 T 1) / 2 +
        4 * radialCommutatorBudget T us *
          Real.sqrt (angularEdgeHeatConstant ε 0 L z.bound w.bound T 1)

theorem radialPositionAngular_projectionWord_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (us : List CompactRadialProfile) (z w : CompactRadialProfile) {v t T : ℝ}
    (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hs : ∀ u ∈ us, v + u.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2) :
    let Y := projectionWord (positionProjection Ω) (us.map (fun u => u.letter (d := d) T v))
    let E := fun U : OrthogonalFrame d => (z.symbol v).operator volume *
      multiplierCommutator (frameAngularSymbol ε r a U) (positionProjection Ω) *
        (w.symbol v).operator volume
    (∀ U, IsTraceClass (E U * Y)) ∧
      Integrable (fun U => operatorTrace (E U * Y)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (E U * Y)‖ ∂frameAverage d) ≤
        radialAngularProjectionWordConstant ε L T us z w *
          relativeHeatMass Ω hfinite / Real.sqrt d := by
  let P := positionProjection Ω
  let letters := us.map (fun u => u.letter (d := d) T v)
  let Y := projectionWord P letters
  let U₀ := projectionFreeProduct letters
  let R := Y - P * U₀
  let m := z.symbol (d := d) v
  let n := w.symbol (d := d) v
  let z' := CompactRadialProfile.withEndpoint us z
  let m' := z'.symbol (d := d) v
  let E := fun U : OrthogonalFrame d => m.operator volume *
    multiplierCommutator (frameAngularSymbol ε r a U) P * n.operator volume
  let Z := fun U : OrthogonalFrame d => m'.operator volume *
    multiplierCommutator (frameAngularSymbol ε r a U) P * n.operator volume * P
  have hc : ∀ u ∈ letters, ProjectionLetterControlled P (relativeHeatMass Ω hfinite) u := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    exact w.letter_controlled Ω hfinite hpos hd (hs w hw) ht htT hp
  have hred := projectionWord_reduction P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd) letters hc
  have hR : IsHilbertSchmidt R := hred.2.1
  have hnR : hilbertSchmidtNorm R ≤
      (4 * radialCommutatorBudget T us) * Real.sqrt (relativeHeatMass Ω hfinite) := by
    have h := hred.2.2
    have hb : projectionCommutatorBudget letters = radialCommutatorBudget T us :=
      (radialProjectionWord_budgets (d := d) T v us).2.1
    rw [hb] at h
    exact (le_add_of_nonneg_left (hilbertSchmidtNorm_nonneg _)).trans h
  have hC : 0 ≤ 4 * radialCommutatorBudget T us := by
    have hb := (radialProjectionWord_budgets (d := d) T v us).2.1
    have hnon := projectionCommutatorBudget_nonneg (us.map (fun u => u.letter (d := d) T v))
    rw [hb] at hnon
    positivity
  have hpair := radialPositionAngular_pairing_trace_le Ω hfinite hpos hd ε r a ha hr
    z w hz hw ht htT hp R hR hC hnR
  have him : Integrable (fun ξ => ‖m.symbol ξ‖ ^ 2) :=
    shellSupportedSymbol_norm_sq_integrable t m (z.symbol_supported hz)
  have hin : Integrable (fun ξ => ‖n.symbol ξ‖ ^ 2) :=
    shellSupportedSymbol_norm_sq_integrable t n (w.symbol_supported hw)
  have hMP := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite m him
  have hNP := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite n hin
  have hE (U : OrthogonalFrame d) : IsHilbertSchmidt (E U) :=
    positionAngular_supported_isHilbertSchmidt Ω hfinite m n _ him
  have hEP (U : OrthogonalFrame d) : IsTraceClass (E U * P) :=
    (projectionEdge_trace_antisymmetric P ((frameAngularSymbol ε r a U).operator volume)
      (m.operator volume) (n.operator volume) (boundedSymbol_operator_mul_comm volume _ _)
      (boundedSymbol_operator_mul_comm volume _ _) hMP hNP).1
  have hU₀m : U₀ * m.operator volume = m'.operator volume := by
    change projectionFreeProduct (us.map (fun u => u.letter (d := d) T v)) *
      (z.symbol v).operator volume = ((CompactRadialProfile.withEndpoint us z).symbol v).operator volume
    rw [radialProjectionWord_freeProduct]
    exact CompactRadialProfile.product_endpoint_operator v us z
  have hcollapsed (U : OrthogonalFrame d) :
      operatorTrace (E U * (P * U₀)) = operatorTrace (Z U) := by
    have ht := operatorTrace_cyclic (hEP U) U₀
    simp only [← ContinuousLinearMap.mul_def] at ht
    calc
      _ = operatorTrace (U₀ * (E U * P)) := by
        simpa only [mul_assoc] using ht.symm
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
    have hz0 := z.zero_below x (by linarith only [hx, hzR])
    rw [← CompactRadialProfile.withEndpoint_profile]
    rw [hz0, mul_zero]
  have hww : ∀ x : ℝ, x < -R₀ → w.profile x = 0 := by
    intro x hx
    have hwR : (w.radius : ℝ) ≤ R₀ := le_max_right _ _
    exact w.zero_below x (by linarith only [hx, hwR])
  have hedge := radialProjectionEdge_average_trace_le Ω hfinite hpos hd ε r a ha hr
    (z'.smooth.of_le (by norm_num)) (w.smooth.of_le (by norm_num))
    z'.bound z'.derivativeBound w.bound w.derivativeBound
    z'.abs_le_bound z'.abs_deriv_le_bound w.abs_le_bound w.abs_deriv_le_bound
    hzz hww hR₀ ht htT hp
  change (∀ U, IsTraceClass (Z U)) ∧
    Integrable (fun U => operatorTrace (Z U)) (frameAverage d) ∧ _ at hedge
  have hcyclic (U : OrthogonalFrame d) :
      operatorTrace (E U * R) = operatorTrace (R * E U) :=
    operatorTrace_hilbertSchmidt_mul_cyclic (hE U) hR
  have hiR : Integrable (fun U => operatorTrace (E U * R)) (frameAverage d) :=
    hpair.2.1.congr (Filter.Eventually.of_forall fun U => (hcyclic U).symm)
  have hsplit (U : OrthogonalFrame d) : E U * Y = E U * (P * U₀) + E U * R := by
    dsimp only [R]
    rw [mul_sub]
    abel
  have hcollapsedClass (U : OrthogonalFrame d) : IsTraceClass (E U * (P * U₀)) := by
    simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using (hEP U).comp_right U₀
  have htraceSplit (U : OrthogonalFrame d) :
      operatorTrace (E U * Y) = operatorTrace (Z U) + operatorTrace (E U * R) := by
    rw [hsplit, operatorTrace_add (hcollapsedClass U)
      (hilbertSchmidt_mul_isTraceClass (hE U) hR), hcollapsed]
  have hi : Integrable (fun U => operatorTrace (E U * Y)) (frameAverage d) :=
    (hedge.2.1.add hiR).congr (Filter.Eventually.of_forall fun U => (htraceSplit U).symm)
  refine ⟨fun U => hsplit U ▸ (hcollapsedClass U).add
    (hilbertSchmidt_mul_isTraceClass (hE U) hR), hi, ?_⟩
  have hpoint : ∀ᵐ U ∂frameAverage d, ‖operatorTrace (E U * Y)‖ ≤
      ‖operatorTrace (Z U)‖ + ‖operatorTrace (E U * R)‖ :=
    Filter.Eventually.of_forall fun U => by rw [htraceSplit]; exact norm_add_le _ _
  have h := integral_mono_ae hi.norm (hedge.2.1.norm.add hiR.norm) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_add hedge.2.1.norm hiR.norm] at h
  simp_rw [hcyclic] at h
  apply h.trans ((add_le_add hedge.2.2 hpair.2.2).trans_eq ?_)
  dsimp only [radialAngularProjectionWordConstant, z']
  ring

theorem uniform_radialPositionAngular_projectionWords {T : ℝ} (_hT : 0 ≤ T) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ v : ℝ,
          ∀ us : List CompactRadialProfile, ∀ z w : CompactRadialProfile,
            v + z.radius ≤ t → v + w.radius ≤ t →
              (∀ u ∈ us, v + u.radius ≤ t) → ∀ ε : ℝ≥0, ∀ r : Point d,
                ∀ a : BoundedContinuousFunction (ℝ × ℝ) ℝ, ∀ L : ℝ≥0,
                  LipschitzWith L a →
                    (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                      let Y := projectionWord (positionProjection Ω)
                        (us.map (fun u => u.letter (d := d) T v))
                      let E := fun U : OrthogonalFrame d => (z.symbol v).operator volume *
                        multiplierCommutator (frameAngularSymbol ε r a U) (positionProjection Ω) *
                          (w.symbol v).operator volume
                      (∀ U, IsTraceClass (E U * Y)) ∧
                        Integrable (fun U => operatorTrace (E U * Y)) (frameAverage d) ∧
                          (∫ U, ‖operatorTrace (E U * Y)‖ ∂frameAverage d) ≤
                            radialAngularProjectionWordConstant ε L T us z w *
                              relativeHeatMass Ω hfinite / Real.sqrt d := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * T)
  refine ⟨max D 4, ?_⟩
  intro d hd Ω hfinite hpos t ht htT v us z w hz hw hs ε r a L ha hr
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hp : 2 * |t| ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    linarith only [hD, hDd, htT]
  exact radialPositionAngular_projectionWord_trace_le Ω hfinite hpos hd4 ε r a ha hr
    us z w hz hw hs ht htT hp

end HighDimensionalNeumannPolya
