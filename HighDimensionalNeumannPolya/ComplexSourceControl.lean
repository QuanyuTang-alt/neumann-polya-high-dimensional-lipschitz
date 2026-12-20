module

public import HighDimensionalNeumannPolya.SourceLayerPieces
public import HighDimensionalNeumannPolya.BoundedSymbolLinear
public import Mathlib.Analysis.Complex.RealDeriv

/-!
Complex source symbols with actual real momentum derivatives. Taking
real and imaginary parts preserves every support and polynomial bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def ComplexSourcePolynomialControl (ε : ℝ≥0) (t : ℝ) (N : ℕ) (C : ℝ)
    (f : Point d → ℂ) : Prop :=
  ∀ e : Point d, ‖e‖ = 1 → ∀ ξ : Point d,
    -1 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ →
      ‖f (physicalMomentum ξ)‖ ≤ C * sourcePolynomialBase ε t e ξ ^ N ∧
        ‖fderiv ℝ f (physicalMomentum ξ) e‖ ≤ C * sourcePolynomialBase ε t e ξ ^ N

def ComplexPhysicalSourceSupported (ε : ℝ≥0) (t : ℝ) (f : Point d → ℂ) : Prop :=
  ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y < -1 → f y = 0

def ComplexPhysicalBandSupported (s : Finset (Fin d)) (f : Point d → ℂ) : Prop :=
  ∀ y, y ∉ coordinateBand s (1 / 5) → f y = 0

def ComplexPhysicalLowerSupported (b : Point d → ℝ) (H : ℝ)
    (f : Point d → ℂ) : Prop :=
  ∀ y, b y < H → f y = 0

theorem fderiv_re_apply {f : Point d → ℂ} (hf : Differentiable ℝ f)
    (y e : Point d) :
    fderiv ℝ (fun z => (f z).re) y e = (fderiv ℝ f y e).re := by
  have h := Complex.reCLM.hasFDerivAt.comp y (hf y).hasFDerivAt
  change HasFDerivAt (fun z => (f z).re) _ y at h
  rw [h.fderiv]
  rfl

theorem fderiv_im_apply {f : Point d → ℂ} (hf : Differentiable ℝ f)
    (y e : Point d) :
    fderiv ℝ (fun z => (f z).im) y e = (fderiv ℝ f y e).im := by
  have h := Complex.imCLM.hasFDerivAt.comp y (hf y).hasFDerivAt
  change HasFDerivAt (fun z => (f z).im) _ y at h
  rw [h.fderiv]
  rfl

theorem ComplexSourcePolynomialControl.re {ε : ℝ≥0} {t C : ℝ} {N : ℕ}
    {f : Point d → ℂ} (hc : ComplexSourcePolynomialControl ε t N C f)
    (hf : Differentiable ℝ f) :
    SourcePolynomialControl ε t N C (fun y => (f y).re) := by
  intro e he ξ hx
  obtain ⟨hv, hd⟩ := hc e he ξ hx
  constructor
  · exact (Complex.abs_re_le_norm _).trans hv
  · rw [fderiv_re_apply hf]
    exact (Complex.abs_re_le_norm _).trans hd

theorem ComplexSourcePolynomialControl.im {ε : ℝ≥0} {t C : ℝ} {N : ℕ}
    {f : Point d → ℂ} (hc : ComplexSourcePolynomialControl ε t N C f)
    (hf : Differentiable ℝ f) :
    SourcePolynomialControl ε t N C (fun y => (f y).im) := by
  intro e he ξ hx
  obtain ⟨hv, hd⟩ := hc e he ξ hx
  constructor
  · exact (Complex.abs_im_le_norm _).trans hv
  · rw [fderiv_im_apply hf]
    exact (Complex.abs_im_le_norm _).trans hd

theorem ComplexPhysicalSourceSupported.re {ε : ℝ≥0} {t : ℝ}
    {f : Point d → ℂ} (hs : ComplexPhysicalSourceSupported ε t f) :
    PhysicalSourceSupported ε t (fun y => (f y).re) := by
  intro y hy
  change (f y).re = 0
  rw [hs y hy, Complex.zero_re]

theorem ComplexPhysicalSourceSupported.im {ε : ℝ≥0} {t : ℝ}
    {f : Point d → ℂ} (hs : ComplexPhysicalSourceSupported ε t f) :
    PhysicalSourceSupported ε t (fun y => (f y).im) := by
  intro y hy
  change (f y).im = 0
  rw [hs y hy, Complex.zero_im]

theorem ComplexPhysicalBandSupported.re {s : Finset (Fin d)} {f : Point d → ℂ}
    (hb : ComplexPhysicalBandSupported s f) :
    PhysicalBandSupported s (fun y => (f y).re) := by
  intro y hy
  change (f y).re = 0
  rw [hb y hy, Complex.zero_re]

theorem ComplexPhysicalBandSupported.im {s : Finset (Fin d)} {f : Point d → ℂ}
    (hb : ComplexPhysicalBandSupported s f) :
    PhysicalBandSupported s (fun y => (f y).im) := by
  intro y hy
  change (f y).im = 0
  rw [hb y hy, Complex.zero_im]

theorem ComplexPhysicalLowerSupported.re {b : Point d → ℝ} {H : ℝ}
    {f : Point d → ℂ} (hl : ComplexPhysicalLowerSupported b H f) :
    PhysicalLowerSupported b H (fun y => (f y).re) := by
  intro y hy
  change (f y).re = 0
  rw [hl y hy, Complex.zero_re]

theorem ComplexPhysicalLowerSupported.im {b : Point d → ℝ} {H : ℝ}
    {f : Point d → ℂ} (hl : ComplexPhysicalLowerSupported b H f) :
    PhysicalLowerSupported b H (fun y => (f y).im) := by
  intro y hy
  change (f y).im = 0
  rw [hl y hy, Complex.zero_im]

theorem SourcePolynomialControl.ofReal {ε : ℝ≥0} {t C : ℝ} {N : ℕ}
    {f : Point d → ℝ} (hc : SourcePolynomialControl ε t N C f)
    (hf : Differentiable ℝ f) :
    ComplexSourcePolynomialControl ε t N C (fun y => (f y : ℂ)) := by
  intro e he ξ hx
  obtain ⟨hv, hd⟩ := hc e he ξ hx
  have h := Complex.ofRealCLM.hasFDerivAt.comp (physicalMomentum ξ)
    (hf (physicalMomentum ξ)).hasFDerivAt
  change HasFDerivAt (fun y => (f y : ℂ)) _ (physicalMomentum ξ) at h
  constructor
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using hv
  · rw [h.fderiv]
    simpa only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      Complex.norm_real, Real.norm_eq_abs] using hd

theorem complexSourcePolynomialControl_one (ε : ℝ≥0) (t : ℝ) :
    ComplexSourcePolynomialControl (d := d) ε t 0 1 (fun _ => (1 : ℂ)) := by
  intro e _ ξ _
  constructor
  · simp
  · rw [show (fun _ : Point d => (1 : ℂ)) = Function.const (Point d) 1 from rfl,
      fderiv_const]
    simp

theorem ComplexSourcePolynomialControl.mul {ε : ℝ≥0} {t C D : ℝ} {N M : ℕ}
    {f g : Point d → ℂ} (hc : ComplexSourcePolynomialControl ε t N C f)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hd : ComplexSourcePolynomialControl ε t M D g) :
    ComplexSourcePolynomialControl ε t (N + M) (2 * C * D) (fun y => f y * g y) := by
  intro e he ξ hx
  obtain ⟨hfv, hfd⟩ := hc e he ξ hx
  obtain ⟨hgv, hgd⟩ := hd e he ξ hx
  let B := sourcePolynomialBase ε t e ξ
  have hB : 0 ≤ B := sourcePolynomialBase_nonneg ε t e ξ
  have hval := mul_le_mul hfv hgv (norm_nonneg _) (mul_nonneg hC (pow_nonneg hB N))
  have h₁ := mul_le_mul hfd hgv (norm_nonneg _) (mul_nonneg hC (pow_nonneg hB N))
  have h₂ := mul_le_mul hfv hgd (norm_nonneg _) (mul_nonneg hC (pow_nonneg hB N))
  have heq : C * B ^ N * (D * B ^ M) = C * D * B ^ (N + M) := by
    rw [pow_add]
    ring
  have hnon : 0 ≤ C * D * B ^ (N + M) := by positivity
  constructor
  · rw [norm_mul]
    exact (hval.trans_eq heq).trans (by
      change _ ≤ 2 * C * D * B ^ (N + M)
      nlinarith only [hnon])
  · have h := (hf (physicalMomentum ξ)).hasFDerivAt.mul
      (hg (physicalMomentum ξ)).hasFDerivAt
    change HasFDerivAt (fun y => f y * g y) _ (physicalMomentum ξ) at h
    rw [h.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact (norm_add_le _ _).trans (by
      rw [norm_mul, norm_mul]
      calc
        _ ≤ C * B ^ N * (D * B ^ M) + C * B ^ N * (D * B ^ M) := by
          simpa only [mul_comm] using add_le_add h₂ h₁
        _ = 2 * C * D * sourcePolynomialBase ε t e ξ ^ (N + M) := by
          change _ = 2 * C * D * B ^ (N + M)
          rw [pow_add]
          ring)

theorem ComplexSourcePolynomialControl.pow {ε : ℝ≥0} {t C : ℝ} {N : ℕ}
    {f : Point d → ℂ} (hc : ComplexSourcePolynomialControl ε t N C f)
    (hf : Differentiable ℝ f) (hC : 0 ≤ C) (n : ℕ) :
    ComplexSourcePolynomialControl ε t (n * N) ((2 * C) ^ n) (fun y => f y ^ n) := by
  induction n with
  | zero => simpa only [zero_mul, pow_zero] using complexSourcePolynomialControl_one ε t
  | succ n ih =>
    have h := ih.mul (hf.pow n) hf (pow_nonneg (mul_nonneg (by norm_num) hC) n) hC hc
    rw [Nat.succ_mul, show (2 * C) ^ (n + 1) = 2 * (2 * C) ^ n * C by
      rw [pow_succ]; ring]
    simpa only [pow_succ] using h

theorem ComplexSourcePolynomialControl.mono_degree {ε : ℝ≥0} {t C : ℝ} {N M : ℕ}
    {f : Point d → ℂ} (hc : ComplexSourcePolynomialControl ε t N C f)
    (hC : 0 ≤ C) (hNM : N ≤ M) :
    ComplexSourcePolynomialControl ε t M C f := by
  intro e he ξ hx
  have hpow := pow_le_pow_right₀ (sourcePolynomialBase_one_le ε t e ξ) hNM
  have h := mul_le_mul_of_nonneg_left hpow hC
  exact ⟨(hc e he ξ hx).1.trans h, (hc e he ξ hx).2.trans h⟩

theorem ComplexSourcePolynomialControl.add {ε : ℝ≥0} {t C D : ℝ} {N : ℕ}
    {f g : Point d → ℂ} (hc : ComplexSourcePolynomialControl ε t N C f)
    (hd : ComplexSourcePolynomialControl ε t N D g)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    ComplexSourcePolynomialControl ε t N (C + D) (fun y => f y + g y) := by
  intro e he ξ hx
  obtain ⟨hfv, hfd⟩ := hc e he ξ hx
  obtain ⟨hgv, hgd⟩ := hd e he ξ hx
  constructor
  · exact (norm_add_le _ _).trans ((add_le_add hfv hgv).trans_eq (by ring))
  · have h := (hf (physicalMomentum ξ)).hasFDerivAt.add
      (hg (physicalMomentum ξ)).hasFDerivAt
    change HasFDerivAt (fun y => f y + g y) _ (physicalMomentum ξ) at h
    rw [h.fderiv, add_apply]
    exact (norm_add_le _ _).trans ((add_le_add hfd hgd).trans_eq (by ring))

theorem complexSourcePolynomialControl_const (ε : ℝ≥0) (t : ℝ) (z : ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hz : ‖z‖ ≤ C) :
    ComplexSourcePolynomialControl (d := d) ε t 0 C (fun _ => z) := by
  intro e _ ξ _
  constructor
  · simpa only [pow_zero, mul_one] using hz
  · rw [show (fun _ : Point d => z) = Function.const (Point d) z from rfl, fderiv_const]
    simpa only [Pi.zero_apply, zero_apply, norm_zero, pow_zero, mul_one] using hC

theorem ComplexSourcePolynomialControl.neg {ε : ℝ≥0} {t C : ℝ} {N : ℕ}
    {f : Point d → ℂ} (hc : ComplexSourcePolynomialControl ε t N C f) :
    ComplexSourcePolynomialControl ε t N C (fun y => -f y) := by
  intro e he ξ hx
  constructor
  · simpa only [norm_neg] using (hc e he ξ hx).1
  · change ‖fderiv ℝ (-f) (physicalMomentum ξ) e‖ ≤ _
    rw [fderiv_neg]
    simpa only [neg_apply, norm_neg] using (hc e he ξ hx).2

theorem ComplexSourcePolynomialControl.sub {ε : ℝ≥0} {t C D : ℝ} {N : ℕ}
    {f g : Point d → ℂ} (hc : ComplexSourcePolynomialControl ε t N C f)
    (hd : ComplexSourcePolynomialControl ε t N D g)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    ComplexSourcePolynomialControl ε t N (C + D) (fun y => f y - g y) := by
  simpa only [sub_eq_add_neg] using hc.add hd.neg hf hg.neg

end HighDimensionalNeumannPolya
