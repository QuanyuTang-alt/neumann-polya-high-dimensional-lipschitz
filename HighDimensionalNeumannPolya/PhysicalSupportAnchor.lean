module

public import HighDimensionalNeumannPolya.RetainedGMarkedProfiles
public import HighDimensionalNeumannPolya.RetainedPathTraces

/-!
A bounded smooth anchor which is exactly one on the original physical
support. Its support uses time t + 1 and its constants are independent
of the dimension and both retained cutoff thresholds.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem physicalXSymbol_time_add (ε : ℝ≥0) (t s : ℝ) (y : Point d) :
    physicalXSymbol ε ((d : ℝ) / 2) (t + s) y =
      physicalXSymbol ε ((d : ℝ) / 2) t y + s := by
  unfold physicalXSymbol
  ring

theorem PhysicalSupported.time_mono {ε : ℝ≥0} {t s : ℝ}
    {f : Point d → ℝ} (hs : PhysicalSupported ε t f) (hts : t ≤ s) :
    PhysicalSupported ε s f := by
  intro y hy
  apply hs y
  unfold physicalXSymbol at hy ⊢
  linarith only [hy, hts]

theorem PhysicalPolynomialControl.time_mono {ε : ℝ≥0} {t s C : ℝ}
    {N : ℕ} {f : Point d → ℝ} (hs : PhysicalSupported ε t f)
    (hc : PhysicalPolynomialControl ε t N C f) (hC : 0 ≤ C) :
    PhysicalPolynomialControl ε s N C f := by
  intro e he ξ _
  by_cases hx : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ
  · exact hc e he ξ hx
  · have hx' : physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum ξ) < 0 := by
      rw [physicalXSymbol_physicalMomentum]
      exact lt_of_not_ge hx
    have hl : PhysicalLowerSupported (physicalXSymbol ε ((d : ℝ) / 2) t) 0 f := hs
    have hd := hl.fderiv_zero
      (contDiff_physicalXSymbol ε ((d : ℝ) / 2) t (n := ⊤)).continuous _ hx'
    rw [hs _ hx', hd]
    simp only [zero_apply, abs_zero]
    exact ⟨mul_nonneg hC (pow_nonneg (endpointPolynomialBase_nonneg ε e ξ) _),
      mul_nonneg hC (pow_nonneg (endpointPolynomialBase_nonneg ε e ξ) _)⟩

def physicalSupportAnchor (ε : ℝ≥0) (t : ℝ) (y : Point d) : ℝ :=
  physicalHighMark (physicalXSymbol ε ((d : ℝ) / 2) (t + 1)) 0 y

theorem contDiff_physicalSupportAnchor (ε : ℝ≥0) (t : ℝ) :
    ContDiff ℝ 1 (physicalSupportAnchor (d := d) ε t) :=
  contDiff_physicalHighMark (contDiff_physicalXSymbol ε _ (t + 1)) 0

theorem physicalSupportAnchor_supported (ε : ℝ≥0) (t : ℝ) :
    PhysicalSupported ε (t + 1) (physicalSupportAnchor (d := d) ε t) :=
  physicalHighMark_lowerSupported _ 0

theorem physicalSupportAnchor_nonneg (ε : ℝ≥0) (t : ℝ) (y : Point d) :
    0 ≤ physicalSupportAnchor ε t y :=
  Real.smoothTransition.nonneg _

theorem physicalSupportAnchor_le_one (ε : ℝ≥0) (t : ℝ) (y : Point d) :
    physicalSupportAnchor ε t y ≤ 1 :=
  Real.smoothTransition.le_one _

theorem physicalSupportAnchor_eq_one (ε : ℝ≥0) (t : ℝ) (y : Point d)
    (hy : 0 ≤ physicalXSymbol ε ((d : ℝ) / 2) t y) :
    physicalSupportAnchor ε t y = 1 := by
  unfold physicalSupportAnchor physicalHighMark
  rw [sub_zero, physicalXSymbol_time_add]
  exact Real.smoothTransition.one_of_one_le (by linarith only [hy])

theorem PhysicalSupported.anchor_mul {ε : ℝ≥0} {t : ℝ} {f : Point d → ℝ}
    (hs : PhysicalSupported ε t f) (y : Point d) :
    physicalSupportAnchor ε t y * f y = f y := by
  by_cases hy : 0 ≤ physicalXSymbol ε ((d : ℝ) / 2) t y
  · rw [physicalSupportAnchor_eq_one ε t y hy, one_mul]
  · rw [hs y (lt_of_not_ge hy), mul_zero]

theorem physicalSupportAnchor_control (ε : ℝ≥0) {t T : ℝ}
    (hT : 0 ≤ T) (htT : t ≤ T) :
    PhysicalPolynomialControl (d := d) ε (t + 1) 1
      (highXMarkConstant ε (T + 1)) (physicalSupportAnchor ε t) := by
  exact (physicalPolynomialControl_X ε (by linarith only [hT])
    (by linarith only [htT])).highMark (contDiff_physicalXSymbol ε _ (t + 1))
      (by positivity) 0

def physicalSupportAnchorSymbol (ε : ℝ≥0) (t : ℝ) : BoundedSymbol (Point d) where
  symbol ξ := (physicalSupportAnchor ε t (physicalMomentum ξ) : ℂ)
  measurable := Complex.continuous_ofReal.measurable.comp
    (contDiff_physicalRealSymbol (contDiff_physicalSupportAnchor ε t)).continuous.measurable
  bound := 1
  norm_le ξ := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (physicalSupportAnchor_nonneg ε t _)]
    exact physicalSupportAnchor_le_one ε t _

theorem physicalSupportAnchorSymbol_operator_mul (ε : ℝ≥0) {t : ℝ}
    {f : Point d → ℝ} (hs : PhysicalSupported ε t f)
    (m : BoundedSymbol (Point d)) (hm : ∀ ξ, m.symbol ξ = (f (physicalMomentum ξ) : ℂ)) :
    (physicalSupportAnchorSymbol ε t).operator volume * m.operator volume =
      m.operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change (physicalSupportAnchor ε t (physicalMomentum ξ) : ℂ) * m.symbol ξ = m.symbol ξ
  rw [hm, ← Complex.ofReal_mul, hs.anchor_mul]

theorem physicalSupportAnchorSymbol_mul_retained (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (z : PositiveRetainedGPowers) :
    (physicalSupportAnchorSymbol ε t).operator volume *
      (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G z.powers z.positiveCutoff).operator volume =
        (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G z.powers z.positiveCutoff).operator volume :=
  physicalSupportAnchorSymbol_operator_mul ε
    (physicalRetainedGPower_supported ε ha t l r R G z.powers) _ (fun _ => rfl)

theorem physicalSupportAnchorSymbol_mul_marked (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R G H : ℝ) (z : RetainedGPowers) :
    (physicalSupportAnchorSymbol ε t).operator volume *
      (retainedGMarkedSymbol ε ha ht hl r hr R G H z).operator volume =
        (retainedGMarkedSymbol ε ha ht hl r hr R G H z).operator volume :=
  physicalSupportAnchorSymbol_operator_mul ε
    ((physicalRetainedGPower_supported ε ha t l r R G z).highGCutoff H) _ (fun _ => rfl)

theorem physicalSupportEndpoint_mul_supported (ε : ℝ≥0) {t : ℝ}
    {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) (hs : PhysicalSupported ε t f)
    (m : BoundedSymbol (Point d)) (hm : ∀ ξ, m.symbol ξ = (f (physicalMomentum ξ) : ℂ))
    (ξ : Point d) :
    ((physicalSupportEndpoint ε t d).symbol 0).symbol ξ * m.symbol ξ = m.symbol ξ := by
  by_cases hξ : ‖ξ‖ ≤ frozenFrequencyRadius ε ((d : ℝ) / 2) t
  · rw [physicalSupportEndpoint_eq_one ε t ξ hξ, one_mul]
  · have hz := supportedPolynomialBoundedSymbol_supported hf hs ξ (lt_of_not_ge hξ)
    change (f (physicalMomentum ξ) : ℂ) = 0 at hz
    rw [hm, hz, mul_zero]

theorem physicalSupportedKernelAnchor_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) {t : ℝ}
    {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) (hs : PhysicalSupported ε t f)
    (m : BoundedSymbol (Point d)) (hm : ∀ ξ, m.symbol ξ = (f (physicalMomentum ξ) : ℂ))
    (τ : ℝ≥0) (hτ : 0 < τ) (k : RadialKernelKind) :
    IsTraceClass (m.operator volume * k.operator Ω τ hτ *
      (physicalSupportAnchorSymbol ε t).operator volume) := by
  let C := physicalSupportEndpoint ε (t + 1) d
  let E := (physicalSupportAnchorSymbol (d := d) ε t).operator volume
  have hCm : ∀ ξ, (C.symbol 0).symbol ξ * m.symbol ξ = m.symbol ξ :=
    physicalSupportEndpoint_mul_supported ε hf (hs.time_mono (by linarith)) m hm
  have hCE : (C.symbol 0).operator volume * E = E := by
    rw [← boundedSymbolMul_operator]
    apply BoundedSymbol.operator_eq_of_symbol_eq
    exact physicalSupportEndpoint_mul_supported ε (contDiff_physicalSupportAnchor ε t)
      (physicalSupportAnchor_supported ε t) (physicalSupportAnchorSymbol ε t) (fun _ => rfl)
  have ht := (unbudgetedSourceLetter m k).compactOperator_isTraceClass Ω hfinite 0 τ hτ C hCm
  have h := ht.comp_right E
  change IsTraceClass ((m.operator volume * k.operator Ω τ hτ *
    (C.symbol 0).operator volume) * E) at h
  simpa only [mul_assoc, hCE, E] using h

end HighDimensionalNeumannPolya
