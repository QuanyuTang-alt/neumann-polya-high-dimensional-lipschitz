module

public import HighDimensionalNeumannPolya.PrincipalTraceLogEigenvector
public import HighDimensionalNeumannPolya.OriginalSignedAnalyticFamily
public import HighDimensionalNeumannPolya.SignedScalarResolvent
public import HighDimensionalNeumannPolya.OrdinaryCentralScalarH

/-!
The original ordinary and central families have the resolvent segment
defining the trace logarithm at every positive spectral threshold.
Their literal scalar references avoid every positive real value.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem scaled_resolvent_segment_isUnit (A : H →L[ℂ] H)
    (hA : ∀ Λ : ℝ, 0 < Λ → IsUnit (1 - (Λ⁻¹ : ℂ) • A))
    {Λ s : ℝ} (hΛ : 0 < Λ) (hs : 0 ≤ s) :
    IsUnit (1 - (s : ℂ) • ((Λ⁻¹ : ℂ) • A)) := by
  have hu := resolvent_segment_isUnit_of_positive_resolvents A hA
    (s := s / Λ) (div_nonneg hs hΛ.le)
  simpa only [smul_smul, Complex.ofReal_div, div_eq_mul_inv,
    Complex.ofReal_mul, Complex.ofReal_inv] using hu

namespace TraceOperator

def spectralLog (A : TraceOperator H H) (Λ : ℝ) : TraceOperator H H :=
  logOneSub ((Λ⁻¹ : ℂ) • A)

theorem trace_spectralLog (A : TraceOperator H H) {Λ : ℝ} (hΛ : 0 < Λ)
    (hA : ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • A.operator)) :
    operatorTrace (spectralLog A Λ).operator =
      -∫ s : ℝ in 0..1, operatorTrace
        (relativeResolvent ((s : ℂ) • ((Λ⁻¹ : ℂ) • A.operator)) *
          ((Λ⁻¹ : ℂ) • A.operator)) :=
  trace_logOneSub _ (fun _ hs => scaled_resolvent_segment_isUnit A.operator hA hΛ hs.1)

theorem spectralLog_apply_eigenvector (A : TraceOperator H H) {Λ : ℝ}
    (hΛ : 0 < Λ) (z : ℂ) (v : H) (hv : v ≠ 0) (hAv : A.operator v = z • v)
    (hA : ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • A.operator)) :
    (spectralLog A Λ).operator v = Complex.log (1 - (Λ⁻¹ : ℂ) * z) • v := by
  have hz := eigenvector_noPositiveRealValue_of_positive_resolvents A.operator z v hv hAv hA
  have hz' : NoPositiveRealValue ((Λ⁻¹ : ℂ) * z) := by
    rw [← Complex.ofReal_inv]
    exact noPositiveRealValue_smul hz (inv_pos.mpr hΛ)
  exact logOneSub_apply_eigenvector ((Λ⁻¹ : ℂ) • A) _ v
    (by simp only [operator_smul, smul_apply, hAv, smul_smul]) hz'
    (fun _ hs => scaled_resolvent_segment_isUnit A.operator hA hΛ hs.1)

end TraceOperator

variable {d : ℕ}

theorem ordinarySignedAnalyticFamily_log_segment (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l u σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) :
    ∀ s ∈ Icc (0 : ℝ) 1, IsUnit
      (1 - (s : ℂ) • ((Λ⁻¹ : ℂ) • (ordinarySignedAnalyticFamily Ω hfinite ε ha
        (hδ.trans_le hδt) l r j σ b (Complex.I * u)).operator)) := by
  intro s hs
  apply scaled_resolvent_segment_isUnit _ _ hΛ hs.1
  intro L hL
  exact (ordinarySignedAnalyticFamily_resolvent Ω hfinite ε ha hδ hδt hl hl2 hL
    hε hεδ r hr j hσ hu huε b hb hbreal hangular).1

theorem centralSignedAnalyticFamily_log_segment (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (hd : 0 < d)
    {a δ t s u Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) :
    ∀ q ∈ Icc (0 : ℝ) 1, IsUnit
      (1 - (q : ℂ) • ((Λ⁻¹ : ℂ) • (centralSignedAnalyticFamily Ω hfinite ε ha
        (hδ.trans_le hδt) r b ((s : ℂ) + Complex.I * u)).operator)) := by
  intro q hq
  apply scaled_resolvent_segment_isUnit _ _ hΛ hq.1
  intro L hL
  exact (centralSignedAnalyticFamily_resolvent Ω hfinite ε hd ha hδ hδt hs hs2 hL
    hε hu hu2 r hr b hb hbreal hangular).1

theorem noPositiveRealValue_of_relative_denominators (z : ℂ)
    (hz : ∀ Λ : ℝ, 0 < Λ → 1 - (Λ⁻¹ : ℂ) * z ≠ 0) :
    NoPositiveRealValue z := by
  intro r hr he
  apply hz r hr
  rw [he, inv_mul_cancel₀ (show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne'), sub_self]

theorem physicalOrdinarySignedNu_noPositiveRealValue (ε : ℝ≥0)
    {a δ t l u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j)
    (y : Point d) :
    NoPositiveRealValue
      (physicalSignedNu b (physicalOrdinaryInverseRoot ε t l u σ r j) ε a t y) := by
  apply noPositiveRealValue_of_relative_denominators
  intro Λ _
  exact signedScalarRelative_denominator_ne_zero ε a t Λ
    (by positivity : 0 < 3 / 50 * δ * u)
    (fun y hy => physicalOrdinaryDenominator_im_lower ε hδ hδt hl hε hεδ
      r hr j hσ hu huε y (hang y hy)) y

theorem physicalCentralSignedNu_noPositiveRealValue (ε : ℝ≥0) (hd : 0 < d)
    (a t s : ℝ) {u : ℝ} (hu : 0 < u) (r : Point d)
    (b : Point d → ℝ) (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5)
    (y : Point d) :
    NoPositiveRealValue
      (physicalSignedNu b (physicalCentralInverseRoot ε t r ((s : ℂ) + Complex.I * u))
        ε a t y) := by
  apply noPositiveRealValue_of_relative_denominators
  intro Λ _
  apply signedScalarRelative_denominator_ne_zero ε a t Λ hu _ y
  intro z hz
  rw [physicalCentralDenominator_im_on_band ε hd t s u r z (hang z hz)]

end HighDimensionalNeumannPolya
