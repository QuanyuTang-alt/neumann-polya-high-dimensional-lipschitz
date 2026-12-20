module

public import HighDimensionalNeumannPolya.FixedRetainedMarkedComparison
public import HighDimensionalNeumannPolya.LowXRelativeTrace

/-!
Commutators of a marked multiplier times the derivative test of the
actual free reference. A localized intertwiner preserves the marked
gain, instead of using the global norm of the marked multiplier.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem weighted_commutator_control {P b M : H →L[ℂ] H}
    (hbm : b * M = M * b) {B η c e q : ℝ}
    (hq : ‖b‖ ≤ q) (hM : IsHilbertSchmidt (M * P - P * M))
    (hnM : hilbertSchmidtNorm (M * P - P * M) ≤ η * c * Real.sqrt B)
    (hMb : IsHilbertSchmidt (M * b * P - P * M * b))
    (hnMb : hilbertSchmidtNorm (M * b * P - P * M * b) ≤ η * e * Real.sqrt B) :
    IsHilbertSchmidt ((b * P - P * b) * M) ∧
      hilbertSchmidtNorm ((b * P - P * b) * M) ≤ η * (e + q * c) * Real.sqrt B := by
  have hPbM : P * b * M = P * M * b := by
    simpa only [mul_assoc] using congrArg (P * ·) hbm
  have he : (b * P - P * b) * M =
      (M * b * P - P * M * b) - b * (M * P - P * M) := by
    simp only [sub_mul, mul_sub, ← mul_assoc, hbm, hPbM]
    abel
  rw [he]
  refine ⟨hMb.sub (hM.comp_left b), ?_⟩
  have hn := (hilbertSchmidtNorm_comp_left_le hM b).trans
    (mul_le_mul hq hnM (hilbertSchmidtNorm_nonneg _)
      (hq.trans' (norm_nonneg _)))
  exact ((hilbertSchmidtNorm_sub_le hMb (hM.comp_left b)).trans
    (add_le_add hnMb hn)).trans_eq (by ring)

theorem smoothCfc_marked_commutator_control {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    {P b M : H →L[ℂ] H} (hb : IsSelfAdjoint b) (hbm : b * M = M * b)
    (hfm : cfc (fun z : ℂ => f z.re) b * M = M * cfc (fun z : ℂ => f z.re) b)
    {B η c e q : ℝ}
    (hq : ‖cfc (fun z : ℂ => f z.re) b‖ ≤ q)
    (hM : IsHilbertSchmidt (M * P - P * M))
    (hnM : hilbertSchmidtNorm (M * P - P * M) ≤ η * c * Real.sqrt B)
    (hC : IsHilbertSchmidt ((b * P - P * b) * M))
    (hnC : hilbertSchmidtNorm ((b * P - P * b) * M) ≤ η * e * Real.sqrt B) :
    IsHilbertSchmidt (M * cfc (fun z : ℂ => f z.re) b * P -
      P * M * cfc (fun z : ℂ => f z.re) b) ∧
      hilbertSchmidtNorm (M * cfc (fun z : ℂ => f z.re) b * P -
        P * M * cfc (fun z : ℂ => f z.re) b) ≤
          η * (q * c +
            ((2 * Real.pi)⁻¹ * ∫ u : ℝ, ‖angularFourierTransform (deriv f) u‖) * e) *
              Real.sqrt B := by
  let F := cfc (fun z : ℂ => f z.re) b
  have hdef : b * (P * M) - P * M * b = (b * P - P * b) * M := by
    simp only [sub_mul, mul_assoc, ← hbm]
  have hs := smoothCfc_intertwiner_control hf hcomp hf₀ hb hb (P * M) (hdef.symm ▸ hC)
  have hFeq : F * (P * M) - P * M * F = (F * P - P * F) * M := by
    simp only [F, sub_mul, mul_assoc, ← hfm]
  have hFH : IsHilbertSchmidt ((F * P - P * F) * M) := hFeq ▸ hs.1
  have hFN : hilbertSchmidtNorm ((F * P - P * F) * M) ≤
      ((2 * Real.pi)⁻¹ * ∫ u : ℝ, ‖angularFourierTransform (deriv f) u‖) *
        η * e * Real.sqrt B := by
    have hw : 0 ≤ (2 * Real.pi)⁻¹ * ∫ u : ℝ, ‖angularFourierTransform (deriv f) u‖ :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
    rw [hFeq, hdef] at hs
    exact (hs.2.trans (mul_le_mul_of_nonneg_left hnC hw)).trans_eq (by ring)
  have heq : M * F * P - P * M * F =
      F * (M * P - P * M) + (F * P - P * F) * M := by
    have hPFM : P * F * M = P * M * F := by
      simpa only [mul_assoc] using congrArg (P * ·) hfm
    simp only [mul_sub, sub_mul, ← mul_assoc, show F * M = M * F from hfm, hPFM]
    abel
  change IsHilbertSchmidt (M * F * P - P * M * F) ∧ _
  rw [heq]
  refine ⟨(hM.comp_left F).add hFH, ?_⟩
  have hn := (hilbertSchmidtNorm_comp_left_le hM F).trans
    (mul_le_mul hq hnM (hilbertSchmidtNorm_nonneg _) (hq.trans' (norm_nonneg _)))
  exact ((hilbertSchmidtNorm_add_le (hM.comp_left F) hFH).trans
    (add_le_add hn hFN)).trans_eq (by ring)

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def fixedLowXReferenceNormBound (δ R : ℝ) : ℝ :=
  fixedLowXProductBudget δ R [fixedLowXXRootPowers, fixedLowXRootPowers] +
    fixedLowXProductBudget δ R [fixedLowXRootPowers, fixedLowXXRootPowers] +
      fixedLowXProductBudget δ R [fixedLowXRootPowers, fixedLowXSquarePowers, fixedLowXRootPowers]

theorem norm_fixedLowXReference_le (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    ‖fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr‖ ≤ fixedLowXReferenceNormBound δ R := by
  rw [← fixedLowXReferenceSymbol_operator ε ha hδ hδt hl hR r hr]
  exact (BoundedSymbol.norm_operator_le _ volume).trans_eq (by
    simp only [fixedLowXReferenceSymbol, fixedLowXReferenceNormBound, boundedSymbolSub,
      boundedSymbolAdd, boundedSymbolMul, fixedProductLowXSymbol, NNReal.coe_add,
      fixedLowXProductBudget, mul_one]
    change fixedProductLowXBound δ R fixedLowXXRootPowers *
        fixedProductLowXBound δ R fixedLowXRootPowers +
      fixedProductLowXBound δ R fixedLowXRootPowers * fixedProductLowXBound δ R fixedLowXXRootPowers +
      fixedProductLowXBound δ R fixedLowXRootPowers * fixedProductLowXBound δ R fixedLowXSquarePowers *
        fixedProductLowXBound δ R fixedLowXRootPowers = _
    ring)

def fixedRetainedMarkedReferenceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (k : FixedProductMarkKind) (z : FixedProductRetainedPowers) : ℝ :=
  let C := fixedRetainedMarkedCommutatorConstant ε a ha δ T k
  C ((z.advance fixedLowXXRootPowers).advance fixedLowXRootPowers) +
    C ((z.advance fixedLowXRootPowers).advance fixedLowXXRootPowers) +
      C (((z.advance fixedLowXRootPowers).advance fixedLowXSquarePowers).advance fixedLowXRootPowers)

def fixedRetainedMarkedWeightedReferenceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (k : FixedProductMarkKind) (z : FixedProductRetainedPowers) : ℝ :=
  fixedRetainedMarkedReferenceConstant ε a ha δ T k z +
    fixedLowXReferenceNormBound δ R * fixedRetainedMarkedCommutatorConstant ε a ha δ T k z

theorem fixedRetainedMarkedWeightedReferenceConstant_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    {δ T R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (k : FixedProductMarkKind)
    (z : FixedProductRetainedPowers) :
    0 ≤ fixedRetainedMarkedWeightedReferenceConstant ε a ha δ T R k z := by
  unfold fixedRetainedMarkedWeightedReferenceConstant fixedRetainedMarkedReferenceConstant
    fixedLowXReferenceNormBound
  exact add_nonneg (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)) (mul_nonneg (add_nonneg (add_nonneg
      (fixedLowXProductBudget_nonneg hδ hR _) (fixedLowXProductBudget_nonneg hδ hR _))
      (fixedLowXProductBudget_nonneg hδ hR _)) (Real.sqrt_nonneg _))

theorem fixedLowXReference_marked_weighted_commutator_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) {H : ℝ} (hH : 0 ≤ H) (z : FixedProductRetainedPowers) :
    let P := positionProjection Ω
    let b := fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr
    let M := (fixedProductMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R k H z).operator
      volume
    IsHilbertSchmidt ((b * P - P * b) * M) ∧
      hilbertSchmidtNorm ((b * P - P * b) * M) ≤ fixedProductMarkGain ε k H *
        fixedRetainedMarkedWeightedReferenceConstant ε a ha δ T R k z *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  let P := positionProjection Ω
  let b := fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr
  let M (s : FixedProductRetainedPowers) :=
    (fixedProductMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R k H s).operator volume
  let w (u : FixedProductPowers) := (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr u).operator
    volume
  have hm (s : FixedProductRetainedPowers) (u : FixedProductPowers) :
      M s * w u = M (s.advance u) :=
    fixedProductMarkedRetainedSymbol_mul_low_operator ε ha hδ hδt hl hR r hr k H s u
  have hmarked (s : FixedProductRetainedPowers) : IsHilbertSchmidt (M s * P - P * M s) ∧
      hilbertSchmidtNorm (M s * P - P * M s) ≤ fixedProductMarkGain ε k H *
        fixedRetainedMarkedCommutatorConstant ε a ha δ T k s *
          Real.sqrt (relativeHeatMass Ω hfinite) :=
    fixedProductMarkedRetainedSymbol_commutator_control Ω hfinite hpos hd ε ha hδ hδt htT
      hl hl2 hp r hr R k hH s
  have he : M z * b =
      M ((z.advance fixedLowXXRootPowers).advance fixedLowXRootPowers) +
        M ((z.advance fixedLowXRootPowers).advance fixedLowXXRootPowers) -
          M (((z.advance fixedLowXRootPowers).advance fixedLowXSquarePowers).advance
            fixedLowXRootPowers) := by
    change M z * threeWeightReference (w fixedLowXRootPowers) (w fixedLowXXRootPowers)
      (w fixedLowXSquarePowers) = _
    simp only [threeWeightReference, mul_add, mul_sub, ← mul_assoc, hm]
  have h₁ := hmarked ((z.advance fixedLowXXRootPowers).advance fixedLowXRootPowers)
  have h₂ := hmarked ((z.advance fixedLowXRootPowers).advance fixedLowXXRootPowers)
  have h₃ := hmarked (((z.advance fixedLowXRootPowers).advance fixedLowXSquarePowers).advance
    fixedLowXRootPowers)
  have hecomm : M z * b * P - P * M z * b =
      (M ((z.advance fixedLowXXRootPowers).advance fixedLowXRootPowers) * P -
        P * M ((z.advance fixedLowXXRootPowers).advance fixedLowXRootPowers)) +
      (M ((z.advance fixedLowXRootPowers).advance fixedLowXXRootPowers) * P -
        P * M ((z.advance fixedLowXRootPowers).advance fixedLowXXRootPowers)) -
      (M (((z.advance fixedLowXRootPowers).advance fixedLowXSquarePowers).advance
        fixedLowXRootPowers) * P -
        P * M (((z.advance fixedLowXRootPowers).advance fixedLowXSquarePowers).advance
          fixedLowXRootPowers)) := by
    rw [mul_assoc P, he]
    simp only [add_mul, sub_mul, mul_add, mul_sub]
    abel
  have hMb : IsHilbertSchmidt (M z * b * P - P * M z * b) :=
    hecomm ▸ (h₁.1.add h₂.1).sub h₃.1
  have hnMb : hilbertSchmidtNorm (M z * b * P - P * M z * b) ≤ fixedProductMarkGain ε k H *
      fixedRetainedMarkedReferenceConstant ε a ha δ T k z *
        Real.sqrt (relativeHeatMass Ω hfinite) := by
    rw [hecomm]
    exact ((hilbertSchmidtNorm_sub_le (h₁.1.add h₂.1) h₃.1).trans
      (add_le_add (hilbertSchmidtNorm_add_le h₁.1 h₂.1) le_rfl)).trans
      ((add_le_add (add_le_add h₁.2 h₂.2) h₃.2).trans_eq (by
        dsimp only [fixedRetainedMarkedReferenceConstant]; ring))
  have hbm : b * M z = M z * b := by
    rw [show b = (fixedLowXReferenceSymbol ε a ha δ t l R hδ hδt hl hR r hr).operator volume
      from (fixedLowXReferenceSymbol_operator ε ha hδ hδt hl hR r hr).symm]
    exact boundedSymbol_operator_mul_comm volume _ _
  exact weighted_commutator_control hbm (norm_fixedLowXReference_le ε ha hδ hδt hl hR r hr)
    (hmarked z).1 (hmarked z).2 hMb hnMb

def fixedRetainedMarkedDerivativeConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (k : FixedProductMarkKind) (z : FixedProductRetainedPowers)
    (q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  (q : ℝ) * fixedRetainedMarkedCommutatorConstant ε a ha δ T k z +
    smoothTraceFourierConstant f * fixedRetainedMarkedWeightedReferenceConstant ε a ha δ T R k z

theorem fixedRetainedMarkedDerivativeConstant_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    {δ T R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (k : FixedProductMarkKind)
    (z : FixedProductRetainedPowers) (q : ℝ≥0) (f : ℝ → ℂ) :
    0 ≤ fixedRetainedMarkedDerivativeConstant ε a ha δ T R k z q f :=
  add_nonneg (mul_nonneg q.coe_nonneg (Real.sqrt_nonneg _))
    (mul_nonneg (smoothTraceFourierConstant_nonneg f)
      (fixedRetainedMarkedWeightedReferenceConstant_nonneg ε a ha hδ hR k z))

theorem fixedLowXReference_marked_derivative_commutator_control {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) {H : ℝ} (hH : 0 ≤ H) (z : FixedProductRetainedPowers) :
    let P := positionProjection Ω
    let b := fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr
    let M := (fixedProductMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R k H z).operator
      volume
    let F := cfc (fun w : ℂ => deriv f w.re) b
    IsHilbertSchmidt (M * F * P - P * M * F) ∧
      hilbertSchmidtNorm (M * F * P - P * M * F) ≤ fixedProductMarkGain ε k H *
        fixedRetainedMarkedDerivativeConstant ε a ha δ T R k z q f *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  let b := fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr
  let m := fixedProductMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R k H z
  let bs := fixedLowXReferenceSymbol ε a ha δ t l R hδ hδt hl hR r hr
  let F := cfc (fun w : ℂ => deriv f w.re) b
  let n := boundedSymbolRealTest bs (deriv f)
    (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable q hq
  have hn : F = n.operator volume := by
    dsimp only [F, b]
    rw [← fixedLowXReferenceSymbol_operator ε ha hδ hδt hl hR r hr]
    exact boundedSymbolRealTest_cfc bs (deriv f) (contDiff_infty_iff_deriv.mp hf).2.continuous q hq
  have hb : bs.operator volume = b := fixedLowXReferenceSymbol_operator ε ha hδ hδt hl hR r hr
  have hbm : b * m.operator volume = m.operator volume * b := by
    rw [← hb]
    exact boundedSymbol_operator_mul_comm volume _ _
  have hfm : F * m.operator volume = m.operator volume * F := by
    rw [hn]
    exact boundedSymbol_operator_mul_comm volume _ _
  have hnF : ‖F‖ ≤ q := hn ▸ n.norm_operator_le volume
  have hM := fixedProductMarkedRetainedSymbol_commutator_control Ω hfinite hpos hd ε ha hδ hδt
    htT hl hl2 hp r hr R k hH z
  have hC := fixedLowXReference_marked_weighted_commutator_control Ω hfinite hpos hd ε ha hδ hδt
    htT hl hl2 hR hp r hr k hH z
  exact smoothCfc_marked_commutator_control (contDiff_infty_iff_deriv.mp hf).2 hcomp.deriv hf'
    (fixedLowXReference_selfAdjoint ε ha hδ hδt hl hR r hr) hbm hfm hnF hM.1 hM.2 hC.1 hC.2

end HighDimensionalNeumannPolya
