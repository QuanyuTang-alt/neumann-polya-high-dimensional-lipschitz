module

public import HighDimensionalNeumannPolya.ConvexSmoothVariationTrace

/-!
The off-position term in the source trace derivative. The literal free
derivative has a high commutator, and the other factor is controlled by
the actual smooth two-defect comparison.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem hilbertSchmidtNorm_smul [CompleteSpace H] [CompleteSpace K] (z : ℂ) (A : H →L[ℂ] K) :
    hilbertSchmidtNorm (z • A) = ‖z‖ * hilbertSchmidtNorm A := by
  rw [hilbertSchmidtNorm, hilbertSchmidtSq_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  rfl

open NeumannProduct (Point)
open ComplexNeumann

def convexDerivativeCommutatorConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T : ℝ) : ℝ :=
  4 * convexRetainedMarkedCommutatorConstant ε a ha δ T .highX convexDerivativeQuadraticPowers +
    3 * convexRetainedMarkedCommutatorConstant ε a ha δ T .highX convexDerivativeQuarticPowers

variable {d : ℕ}

theorem convexDerivative_commutator_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    let hR0 : 0 ≤ R := (by linarith)
    let P := positionProjection Ω
    let b' := (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr).operator volume
    IsHilbertSchmidt (b' * P - P * b') ∧ hilbertSchmidtNorm (b' * P - P * b') ≤
      fixedProductMarkGain ε .highX (2 * (R - 1)) *
        convexDerivativeCommutatorConstant ε a ha δ T * Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hR0 : 0 ≤ R := by linarith
  let P := positionProjection Ω
  let M (z : ConvexRetainedPowers) :=
    (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr
      R s .highX (2 * (R - 1)) z).operator volume
  have hc (z : ConvexRetainedPowers) := convexMarkedRetainedSymbol_commutator_control Ω hfinite hpos
    hd ε ha hδ hδt htT hl hl2 hs hs1 hp r hr R .highX (H := 2 * (R - 1)) (by linarith) z
  have h₁ := hc convexDerivativeQuadraticPowers
  have h₂ := hc convexDerivativeQuarticPowers
  have he :
      (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr).operator volume * P -
          P * (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr).operator volume =
      (4 : ℂ) • (M convexDerivativeQuadraticPowers * P - P * M convexDerivativeQuadraticPowers) -
        (3 : ℂ) • (M convexDerivativeQuarticPowers * P - P * M convexDerivativeQuarticPowers) := by
    rw [convexDerivativeSymbol_marked_decomposition ε ha hδ hδt hl hR0 hs hs1 r hr]
    dsimp only [M]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  dsimp only
  rw [he]
  refine ⟨(h₁.1.smul 4).sub (h₂.1.smul 3), ?_⟩
  apply (hilbertSchmidtNorm_sub_le (h₁.1.smul 4) (h₂.1.smul 3)).trans
  rw [hilbertSchmidtNorm_smul, hilbertSchmidtNorm_smul]
  have hn4 : ‖(4 : ℂ)‖ = (4 : ℝ) := by norm_num
  have hn3 : ‖(3 : ℂ)‖ = (3 : ℝ) := by norm_num
  rw [hn4, hn3]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁.2 (by norm_num : (0 : ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left h₂.2 (by norm_num : (0 : ℝ) ≤ 3))).trans_eq
      (by dsimp only [convexDerivativeCommutatorConstant]; ring)

theorem convexDerivativeLeak_trace_control {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let hR0 : 0 ≤ R := (by linarith)
    let P := positionProjection Ω
    let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ s
    let b' := (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr).operator volume
    IsTraceClass (cfc (fun z : ℂ => f z.re) A * (1 - P) * b' * P) ∧
      ‖operatorTrace (cfc (fun z : ℂ => f z.re) A * (1 - P) * b' * P)‖ ≤
        fixedProductMarkGain ε .highX (2 * (R - 1)) *
          (convexSmoothDefectConstant ε a ha δ T R f *
            convexDerivativeCommutatorConstant ε a ha δ T) * relativeHeatMass Ω hfinite := by
  have hR0 : 0 ≤ R := by linarith
  have ht : 0 < t := hδ.trans_le hδt
  have hp0 : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht.le]
    have hp' := hp
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp'
    linarith only [hp', sq_nonneg (ε : ℝ)]
  let P := positionProjection Ω
  let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ s
  let b := convexReference ε a ha δ t l R hδ hδt hl hR0 r hr s
  let b' := (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr).operator volume
  let F := cfc (fun z : ℂ => f z.re) A
  let G := cfc (fun z : ℂ => f z.re) b
  have hPP : P * P = P := positionProjection_idempotent Ω
  have hE := convexDampedNumerator_smooth_control hf hcomp hf₀ Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR0 hs hs1 hp r hr τ hτ
  have hc := convexDerivative_commutator_control Ω hfinite hpos hd ε ha hδ hδt htT hl hl2
    hR hs hs1 hp0 r hr
  have heF : F * (1 - P) = (F - G * P) * (1 - P) := by
    simp only [sub_mul, mul_sub, mul_one, mul_assoc, hPP]
    abel
  have hF : IsHilbertSchmidt (F * (1 - P)) := heF ▸ hE.1.comp_right (1 - P)
  have hnF : hilbertSchmidtNorm (F * (1 - P)) ≤
      convexSmoothDefectConstant ε a ha δ T R f * Real.sqrt (relativeHeatMass Ω hfinite) := by
    rw [heF]
    exact (hilbertSchmidtNorm_mul_contraction_right hE.1 (norm_positionComplement_le Ω)).trans hE.2
  have heM : (1 - P) * b' * P = (b' * P - P * b') * P := by
    simp only [sub_mul, one_mul, mul_assoc, hPP]
  have hM : IsHilbertSchmidt ((1 - P) * b' * P) := heM ▸ hc.1.comp_right P
  have hnM : hilbertSchmidtNorm ((1 - P) * b' * P) ≤
      fixedProductMarkGain ε .highX (2 * (R - 1)) *
        convexDerivativeCommutatorConstant ε a ha δ T * Real.sqrt (relativeHeatMass Ω hfinite) := by
    rw [heM]
    exact (hilbertSchmidtNorm_mul_contraction_right hc.1 (norm_positionProjection_le Ω)).trans hc.2
  have he : F * (1 - P) * b' * P = (F * (1 - P)) * ((1 - P) * b' * P) := by
    have hQ : (1 - P) * (1 - P) = 1 - P := by
      simp only [mul_sub, sub_mul, one_mul, mul_one, hPP, sub_self, sub_zero]
    rw [← mul_assoc, ← mul_assoc, mul_assoc F (1 - P) (1 - P), hQ]
  have hclass := hilbertSchmidt_mul_isTraceClass hF hM
  dsimp only
  rw [he]
  refine ⟨hclass, ?_⟩
  apply (norm_operatorTrace_le_traceNorm hclass).trans
  apply (traceNorm_hilbertSchmidt_mul_le hF hM).trans
  have hCn : 0 ≤ convexSmoothDefectConstant ε a ha δ T R f * Real.sqrt (relativeHeatMass Ω hfinite) :=
    (hilbertSchmidtNorm_nonneg _).trans hnF
  exact (mul_le_mul hnF hnM (hilbertSchmidtNorm_nonneg _) hCn).trans_eq (by
    calc
      _ = fixedProductMarkGain ε .highX (2 * (R - 1)) *
        (convexSmoothDefectConstant ε a ha δ T R f * convexDerivativeCommutatorConstant ε a ha δ T) *
          Real.sqrt (relativeHeatMass Ω hfinite) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (relativeHeatMass_nonneg Ω hfinite hpos hd)])

theorem cutoffExponential_convexDerivativeLeak (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T : ℝ)
    (f : ℝ → ℂ) :
    CutoffExponentialBound (fullWeightExponent ε / 16)
      (fun R => fixedProductMarkGain ε .highX (2 * (R - 1)) *
        (convexSmoothDefectConstant ε a ha δ T R f * convexDerivativeCommutatorConstant ε a ha δ T)) := by
  have hg := (cutoffExponential_highXGain ε).mono
    (show fullWeightExponent ε / 8 ≤ fullWeightExponent ε / 4 by
      linarith only [fullWeightExponent_pos ε])
  have h := hg.mul_polynomial
    ((cutoffPolynomial_convexSmoothDefect ε a ha δ T f).mul
      (CutoffPolynomialBound.const (convexDerivativeCommutatorConstant ε a ha δ T)))
    (show 0 < fullWeightExponent ε / 8 from div_pos (fullWeightExponent_pos ε) (by norm_num))
  simpa only [show fullWeightExponent ε / 8 / 2 = fullWeightExponent ε / 16 by ring] using h

end HighDimensionalNeumannPolya
