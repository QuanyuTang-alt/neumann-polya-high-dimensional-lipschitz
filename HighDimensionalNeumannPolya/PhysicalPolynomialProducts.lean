module

public import HighDimensionalNeumannPolya.IntegratedDirectionDifference
public import HighDimensionalNeumannPolya.PhysicalInverseDenominator

/-!
Polynomial envelopes for the literal fixed products of X, k and D⁻¹.
Each envelope bounds both the value and its physical unit derivative
on X ≥ 0. Support is kept separately and yields actual square integrability.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def PhysicalPolynomialControl (ε : ℝ≥0) (t : ℝ) (N : ℕ) (C : ℝ)
    (f : Point d → ℝ) : Prop :=
  ∀ e : Point d, ‖e‖ = 1 → ∀ ξ : Point d,
    0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ →
      |f (physicalMomentum ξ)| ≤ C * endpointPolynomialBase ε e ξ ^ N ∧
        |fderiv ℝ f (physicalMomentum ξ) e| ≤ C * endpointPolynomialBase ε e ξ ^ N

theorem PhysicalPolynomialControl.mul {ε : ℝ≥0} {t C D : ℝ} {N M : ℕ}
    {f g : Point d → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g) :
    PhysicalPolynomialControl ε t (N + M) (2 * C * D) (fun y => f y * g y) := by
  intro e he ξ hx
  obtain ⟨hfv, hfd⟩ := hfc e he ξ hx
  obtain ⟨hgv, hgd⟩ := hgc e he ξ hx
  let B := endpointPolynomialBase ε e ξ
  have hB : 0 ≤ B := endpointPolynomialBase_nonneg ε e ξ
  have hval := mul_le_mul hfv hgv (abs_nonneg _) (mul_nonneg hC (pow_nonneg hB N))
  have h₁ := mul_le_mul hfd hgv (abs_nonneg _) (mul_nonneg hC (pow_nonneg hB N))
  have h₂ := mul_le_mul hfv hgd (abs_nonneg _) (mul_nonneg hC (pow_nonneg hB N))
  have hnon : 0 ≤ C * D * B ^ (N + M) := by positivity
  have heq : C * B ^ N * (D * B ^ M) = C * D * B ^ (N + M) := by
    rw [pow_add]
    ring
  change |f (physicalMomentum ξ) * g (physicalMomentum ξ)| ≤ _ ∧ _
  constructor
  · rw [abs_mul]
    exact (hval.trans_eq heq).trans (by change _ ≤ 2 * C * D * B ^ (N + M); nlinarith only [hnon])
  · have hder := (hf.differentiable (by norm_num) (physicalMomentum ξ)).hasFDerivAt.mul
      (hg.differentiable (by norm_num) (physicalMomentum ξ)).hasFDerivAt
    change HasFDerivAt (fun y => f y * g y) _ (physicalMomentum ξ) at hder
    rw [hder.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      calc
        _ ≤ C * B ^ N * (D * B ^ M) + C * B ^ N * (D * B ^ M) := by
          simpa only [mul_comm] using add_le_add h₂ h₁
        _ = 2 * C * D * endpointPolynomialBase ε e ξ ^ (N + M) := by
          change _ = 2 * C * D * B ^ (N + M)
          rw [pow_add]
          ring)

theorem physicalPolynomialControl_one (ε : ℝ≥0) (t : ℝ) :
    PhysicalPolynomialControl (d := d) ε t 0 1 (fun _ => (1 : ℝ)) := by
  intro e _ ξ _
  constructor
  · simp
  · rw [show (fun _ : Point d => (1 : ℝ)) = Function.const (Point d) 1 from rfl,
      fderiv_const]
    simp

theorem PhysicalPolynomialControl.pow {ε : ℝ≥0} {t C : ℝ} {N : ℕ}
    {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) (hC : 0 ≤ C)
    (hfc : PhysicalPolynomialControl ε t N C f) (n : ℕ) :
    PhysicalPolynomialControl ε t (N * n) ((2 * C) ^ n) (fun y => f y ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, Nat.mul_zero] using physicalPolynomialControl_one ε t
  | succ n ih =>
    have h := ih.mul (hf.pow n) hf (pow_nonneg (by positivity) n) hC hfc
    have hcoeff : (2 * C) ^ (n + 1) = 2 * (2 * C) ^ n * C := by
      rw [pow_succ]
      ring
    rw [Nat.mul_succ, hcoeff]
    simpa only [pow_succ] using h

theorem physicalPolynomialControl_X (ε : ℝ≥0) {t T : ℝ}
    (hT : 0 ≤ T) (htT : t ≤ T) :
    PhysicalPolynomialControl (d := d) ε t 1 (1 + T + (40 * ε + 2))
      (physicalXSymbol ε ((d : ℝ) / 2) t) := by
  intro e he ξ hx
  have hB := endpointPolynomialBase_one_le ε e ξ
  have hX := frozenXSymbol_le_endpointPolynomialBase ε hT htT e ξ
  have hz : |⟪physicalMomentum ξ, e⟫_ℝ| ≤ endpointPolynomialBase ε e ξ := by
    unfold endpointPolynomialBase
    linarith only [abs_nonneg (shellX d 0 ξ), regularization_nonneg ε ξ]
  have hε := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 40 * (ε : ℝ))
  simp only [pow_one]
  constructor
  · rw [physicalXSymbol_physicalMomentum, abs_of_nonneg hx]
    exact hX.trans (by
      have h := mul_nonneg (by positivity : 0 ≤ 40 * (ε : ℝ) + 2)
        (endpointPolynomialBase_nonneg ε e ξ)
      nlinarith only [h])
  · exact (physicalXSymbol_direction_le ε _ t _ e he).trans (by
      have h := mul_nonneg (by linarith only [hT] : 0 ≤ 1 + T)
        (endpointPolynomialBase_nonneg ε e ξ)
      nlinarith only [hε, hz, h])

def physicalRootSymbol (ε : ℝ≥0) (a t : ℝ) (y : Point d) : ℝ :=
  FrozenTrial.cutoffRoot a (physicalXSymbol ε ((d : ℝ) / 2) t y)

theorem contDiff_physicalRootSymbol (ε : ℝ≥0) {a : ℝ}
    (ha : 0 < a) (t : ℝ) : ContDiff ℝ 1 (physicalRootSymbol (d := d) ε a t) :=
  (FrozenTrial.cutoffRoot_contDiff ha).of_le (by norm_num) |>.comp
    (contDiff_physicalXSymbol ε _ t)

theorem physicalRootSymbol_physicalMomentum (ε : ℝ≥0) (a t : ℝ) (ξ : Point d) :
    physicalRootSymbol ε a t (physicalMomentum ξ) = frozenRootSymbol ε a t ξ := by
  rw [physicalRootSymbol, physicalXSymbol_physicalMomentum]
  rfl

def physicalRootEnvelopeConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (T : ℝ) : ℝ :=
  1 + T + (FrozenTrial.rootDerivativeBound a ha : ℝ) * (40 * ε + 2)

theorem physicalRootEnvelopeConstant_nonneg (ε : ℝ≥0) {a T : ℝ}
    (ha : 0 < a) (hT : 0 ≤ T) : 0 ≤ physicalRootEnvelopeConstant ε a ha T := by
  unfold physicalRootEnvelopeConstant
  positivity

theorem physicalPolynomialControl_root (ε : ℝ≥0) {a t T : ℝ}
    (ha : 0 < a) (hT : 0 ≤ T) (htT : t ≤ T) :
    PhysicalPolynomialControl (d := d) ε t 1 (physicalRootEnvelopeConstant ε a ha T)
      (physicalRootSymbol ε a t) := by
  intro e he ξ hx
  have hB := endpointPolynomialBase_one_le ε e ξ
  have hB0 := endpointPolynomialBase_nonneg ε e ξ
  have hk := frozenRootSymbol_sq_le ε ha hT htT e ξ
  rw [fullFrequencyWeight_zero_on_support ε 2 t e ξ hx] at hk
  have hroot : |frozenRootSymbol ε a t ξ| ≤ (1 + T) * endpointPolynomialBase ε e ξ := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by linarith only [hT]) hB0)).mp
    simpa only [sq_abs, mul_pow] using hk
  have hder := physicalCutoffRoot_direction_le ε ((d : ℝ) / 2) t ha
    (physicalMomentum ξ) e he
  have hz : |⟪physicalMomentum ξ, e⟫_ℝ| ≤ endpointPolynomialBase ε e ξ := by
    unfold endpointPolynomialBase
    linarith only [abs_nonneg (shellX d 0 ξ), regularization_nonneg ε ξ]
  have hε := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 40 * (ε : ℝ))
  have hcoef : 40 * ε + 2 * |⟪physicalMomentum ξ, e⟫_ℝ| ≤
      (40 * ε + 2) * endpointPolynomialBase ε e ξ := by
    nlinarith only [hε, hz]
  simp only [pow_one]
  constructor
  · rw [physicalRootSymbol_physicalMomentum]
    exact hroot.trans (by
      unfold physicalRootEnvelopeConstant
      have h := mul_nonneg (mul_nonneg (FrozenTrial.rootDerivativeBound a ha).coe_nonneg
        (by positivity : 0 ≤ 40 * (ε : ℝ) + 2)) hB0
      nlinarith only [h])
  · exact (hder.trans (mul_le_mul_of_nonneg_left hcoef
      (FrozenTrial.rootDerivativeBound a ha).coe_nonneg)).trans (by
        unfold physicalRootEnvelopeConstant
        have h := mul_nonneg (by linarith only [hT] : 0 ≤ 1 + T) hB0
        nlinarith only [h])

def physicalInverseSymbol (ε : ℝ≥0) (p t l : ℝ) (r y : Point d) : ℝ :=
  frozenInverseSymbol ε p t l r (momentumToFrequency y)

theorem physicalInverseSymbol_physicalMomentum (ε : ℝ≥0) (p t l : ℝ) (r ξ : Point d) :
    physicalInverseSymbol ε p t l r (physicalMomentum ξ) = frozenInverseSymbol ε p t l r ξ := by
  rw [physicalInverseSymbol, momentumToFrequency_physicalMomentum]

theorem contDiff_physicalInverseSymbol (ε : ℝ≥0) (p t l : ℝ)
    (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    ContDiff ℝ 1 (physicalInverseSymbol ε p t l r) := by
  have hP : ContDiff ℝ 1 (physicalMomentum (d := d)) := by
    let L : Point d →L[ℝ] Point d := (2 * Real.pi) • ContinuousLinearMap.id ℝ (Point d)
    change ContDiff ℝ 1 (fun ξ => L ξ)
    exact L.contDiff
  have hD : ContDiff ℝ 1 (fun ξ : Point d => frozenDSymbol ε t r ξ) := by
    have hreg : ContDiff ℝ 1 (regularization (d := d) ε) :=
      contDiff_regularization ε
    have hinner : ContDiff ℝ 1 (fun ξ : Point d => ⟪physicalMomentum ξ, r⟫_ℝ) :=
      hP.inner ℝ contDiff_const
    unfold frozenDSymbol
    fun_prop
  have hν : ContDiff ℝ 1 (fun ξ : Point d =>
      physicalCentralCutoff p (physicalMomentum ξ)) := by
    exact ((contDiff_physicalCentralCutoff p).of_le (by norm_num)).comp hP
  have hpos (ξ : Point d) : 0 < frozenDSymbol ε t r ξ ^ 2 +
      l * physicalCentralCutoff p (physicalMomentum ξ) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (ht.trans_le (frozenDSymbol_ge ε t r ξ hr)))
      (mul_nonneg hl (FrozenTrial.centralCutoff_nonneg _))
  have hc : ContDiff ℝ 1 (frozenInverseSymbol ε p t l r) := by
    exact ((hD.pow 2).add (hν.const_smul l) |>.sqrt (fun ξ => (hpos ξ).ne')).inv
      (fun ξ => (Real.sqrt_pos.mpr (hpos ξ)).ne')
  exact hc.comp contDiff_momentumToFrequency

theorem physicalInverseSymbol_lipschitz (ε : ℝ≥0) {p t δ l : ℝ}
    (hp : 1 ≤ p) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    LipschitzWith (⟨inverseSymbolLipschitzBound ε δ, inverseSymbolLipschitzBound_nonneg ε hδ⟩ : ℝ≥0)
      (physicalInverseSymbol ε p t l r) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  have h := frozenInverseSymbol_sub_le ε hp hδ hδt hl hl2 r
    (momentumToFrequency y) (momentumToFrequency z) hr
  have he : physicalMomentum (momentumToFrequency y - momentumToFrequency z) = y - z := by
    rw [physicalMomentum, smul_sub, ← physicalMomentum, ← physicalMomentum,
      physicalMomentum_momentumToFrequency, physicalMomentum_momentumToFrequency]
  rw [he] at h
  rw [Real.dist_eq, dist_eq_norm]
  change |frozenInverseSymbol ε p t l r (momentumToFrequency y) -
    frozenInverseSymbol ε p t l r (momentumToFrequency z)| ≤
      inverseSymbolLipschitzBound ε δ * ‖y - z‖
  exact h

theorem physicalPolynomialControl_inverse (hd : 4 ≤ d) (ε : ℝ≥0) {t δ l : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    PhysicalPolynomialControl ε t 0 (δ⁻¹ + inverseSymbolLipschitzBound ε δ)
      (physicalInverseSymbol ε ((d : ℝ) / 2) t l r) := by
  intro e he ξ _
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 1 ≤ (d : ℝ) / 2 := by linarith only [hdR]
  have hD := norm_fderiv_le_of_lipschitz ℝ
    (physicalInverseSymbol_lipschitz ε hp hδ hδt hl hl2 r hr)
    (x₀ := physicalMomentum ξ)
  have hdir := ContinuousLinearMap.le_opNorm
    (fderiv ℝ (physicalInverseSymbol ε ((d : ℝ) / 2) t l r) (physicalMomentum ξ)) e
  rw [he, mul_one, Real.norm_eq_abs] at hdir
  simp only [pow_zero, mul_one]
  constructor
  · rw [physicalInverseSymbol_physicalMomentum,
      abs_of_nonneg (frozenInverseSymbol_nonneg ε _ t l r ξ)]
    exact (frozenInverseSymbol_le_of_le ε _ t l hδ hδt hl r ξ hr).trans
      (le_add_of_nonneg_right (inverseSymbolLipschitzBound_nonneg ε hδ))
  · exact (hdir.trans hD).trans (le_add_of_nonneg_left (inv_pos.mpr hδ).le)

end HighDimensionalNeumannPolya
