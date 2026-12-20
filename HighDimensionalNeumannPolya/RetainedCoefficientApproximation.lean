module

public import HighDimensionalNeumannPolya.RetainedScalarProductApproximation
public import HighDimensionalNeumannPolya.RetainedPenaltyRemoval
public import HighDimensionalNeumannPolya.PhysicalScalarApproximation
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
The scalar approximation theorem applied to the actual retained products:
the regularized root, every numerator and inverse-denominator power, and
every repeated retained-X cutoff. All physical dimensions use the same
two polynomials on the fixed scalar intervals.
-/

@[expose] public noncomputable section

open Set
open scoped Polynomial ContDiff InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def retainedNumeratorProfile (a R : ℝ) (z : FixedProductRetainedPowers) (x : ℝ) : ℝ :=
  x ^ z.powers.m * FrozenTrial.cutoffRoot a x ^ (z.powers.n + 1) *
    (1 - Real.smoothTransition (x - R)) ^ z.q

theorem contDiff_retainedNumeratorProfile {a : ℝ} (ha : 0 < a) (R : ℝ)
    (z : FixedProductRetainedPowers) :
    ContDiff ℝ ∞ (retainedNumeratorProfile a R z) :=
  ((contDiff_id.pow z.powers.m).mul
    ((FrozenTrial.cutoffRoot_contDiff ha).pow (z.powers.n + 1))).mul
      ((contDiff_const.sub
        ((Real.smoothTransition.contDiff (n := ⊤)).comp
          (contDiff_id.sub contDiff_const))).pow z.q)

def inversePowerProfile (j : ℕ) (x : ℝ) : ℝ := x⁻¹ ^ j

theorem inversePowerProfile_hasDerivAt (j : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (inversePowerProfile j)
      ((j : ℝ) * x⁻¹ ^ (j - 1) * (-(x ^ 2)⁻¹)) x := by
  exact (hasDerivAt_inv hx).pow j

theorem inversePowerProfile_deriv (j : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (inversePowerProfile j) x =
      (j : ℝ) * x⁻¹ ^ (j - 1) * (-(x ^ 2)⁻¹) :=
  (inversePowerProfile_hasDerivAt j hx).deriv

theorem inversePowerProfile_continuousOn_deriv (j : ℕ) {δ H : ℝ} (hδ : 0 < δ) :
    ContinuousOn (deriv (inversePowerProfile j)) (Icc δ H) := by
  have hx (x : ℝ) (hx : x ∈ Icc δ H) : x ≠ 0 :=
    (hδ.trans_le hx.1).ne'
  have hi : ContinuousOn (fun x : ℝ => x⁻¹) (Icc δ H) :=
    continuousOn_id.inv₀ hx
  have hsq : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Icc δ H) :=
    (continuousOn_id.pow 2).inv₀ (fun x hx' => pow_ne_zero 2 (hx x hx'))
  apply (((continuousOn_const (c := (j : ℝ))).mul
    (hi.pow (j - 1))).mul hsq.neg).congr
  intro x hx'
  exact inversePowerProfile_deriv j (hx x hx')

theorem retainedXLinear_physicalScalarCoordinates {d : ℕ} (ε : ℝ≥0)
    (p t : ℝ) (r y : Point d) :
    retainedXLinear (physicalScalarCoordinates ε p t r y) =
      physicalXSymbol ε p t y := by
  rw [retainedXLinear_apply]
  change (p - ‖y‖ ^ 2) + physicalRegularization ε y + t =
    p + t + physicalRegularization ε y - ‖y‖ ^ 2
  ring

theorem retainedDenominatorLinear_physicalScalarCoordinates {d : ℕ}
    (ε : ℝ≥0) (p t : ℝ) (r y : Point d) :
    retainedDenominatorLinear (physicalScalarCoordinates ε p t r y) =
      frozenDSymbol ε t r (momentumToFrequency y) := by
  rw [retainedDenominatorLinear_apply]
  change t + physicalRegularization ε y + 2 * ⟪y, r⟫_ℝ + ‖r‖ ^ 2 = _
  rw [frozenDSymbol, physicalMomentum_momentumToFrequency]
  rfl

theorem physicalInverseSymbol_unpenalized_eq {d : ℕ} (ε : ℝ≥0) (p t : ℝ)
    (ht : 0 < t) (r y : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    physicalInverseSymbol ε p t 0 r y =
      (frozenDSymbol ε t r (momentumToFrequency y))⁻¹ := by
  have hD := frozenDSymbol_ge ε t r (momentumToFrequency y) hr
  unfold physicalInverseSymbol frozenInverseSymbol
  rw [zero_mul, add_zero, Real.sqrt_sq (ht.le.trans hD)]

theorem physicalFixedRetainedProduct_eq_scalar {d : ℕ} (ε : ℝ≥0)
    (a t R : ℝ) (ht : 0 < t) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : FixedProductRetainedPowers) :
    physicalFixedRetainedProduct ε a t 0 r R z =
      fun y => retainedScalarProduct (retainedNumeratorProfile a R z)
        (inversePowerProfile z.powers.j)
          (physicalScalarCoordinates ε ((d : ℝ) / 2) t r y) := by
  funext y
  rw [retainedScalarProduct, retainedXLinear_physicalScalarCoordinates,
    retainedDenominatorLinear_physicalScalarCoordinates]
  unfold physicalFixedRetainedProduct physicalLowXPower physicalFixedProduct
    physicalRootSymbol physicalHighMark retainedNumeratorProfile inversePowerProfile
  rw [physicalInverseSymbol_unpenalized_eq ε _ t ht r y hr]
  ring

theorem exists_retainedCoefficient_C1_approximation {a M δ H η : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hδ : 0 < δ) (hδH : δ ≤ H) (hη : 0 < η)
    (R : ℝ) (z : FixedProductRetainedPowers) :
    ∃ q r : ℝ[X], ∀ v : Fin 5 → ℝ,
      retainedXLinear v ∈ Icc (-M) M → retainedDenominatorLinear v ∈ Icc δ H →
        |retainedScalarProduct q.eval r.eval v -
          retainedScalarProduct (retainedNumeratorProfile a R z)
            (inversePowerProfile z.powers.j) v| ≤ η ∧
          ‖fderiv ℝ (fun w => retainedScalarProduct q.eval r.eval w -
              retainedScalarProduct (retainedNumeratorProfile a R z)
                (inversePowerProfile z.powers.j) w) v‖ ≤ η := by
  have hf := contDiff_retainedNumeratorProfile ha R z
  exact exists_retainedScalarProduct_C1_approximation (by linarith only [hM]) hδH
    (fun x _ => hf.differentiable (by norm_num) x)
    (fun x hx => (inversePowerProfile_hasDerivAt _ (hδ.trans_le hx.1).ne').differentiableAt)
    (contDiff_infty_iff_deriv.mp hf).2.continuous.continuousOn
    (inversePowerProfile_continuousOn_deriv _ hδ) hη

theorem exists_physicalRetainedCoefficient_approximation {a M δ H η : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hδ : 0 < δ) (hδH : δ ≤ H) (hη : 0 < η)
    (R : ℝ) (z : FixedProductRetainedPowers) :
    ∃ q r' : ℝ[X], ∀ d : ℕ, ∀ ε : ℝ≥0, ∀ t : ℝ, 0 < t →
      ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
        ∀ y e : Point d, ‖e‖ = 1 →
          physicalXSymbol ε ((d : ℝ) / 2) t y ∈ Icc (-M) M →
            frozenDSymbol ε t r (momentumToFrequency y) ∈ Icc δ H →
              |retainedScalarProduct q.eval r'.eval
                  (physicalScalarCoordinates ε ((d : ℝ) / 2) t r y) -
                physicalFixedRetainedProduct ε a t 0 r R z y| ≤ η ∧
              |fderiv ℝ (fun w => retainedScalarProduct q.eval r'.eval
                  (physicalScalarCoordinates ε ((d : ℝ) / 2) t r w) -
                physicalFixedRetainedProduct ε a t 0 r R z w) y e| ≤
                  η * (2 * |⟪y, e⟫_ℝ| + 40 * ε + ‖r‖) := by
  obtain ⟨q, r', hq⟩ := exists_retainedCoefficient_C1_approximation ha hM hδ hδH hη R z
  refine ⟨q, r', ?_⟩
  intro d ε t ht r hr y e he hX hD
  let v := physicalScalarCoordinates ε ((d : ℝ) / 2) t r y
  have hvX : retainedXLinear v ∈ Icc (-M) M := by
    rwa [retainedXLinear_physicalScalarCoordinates]
  have hvD : retainedDenominatorLinear v ∈ Icc δ H := by
    rwa [retainedDenominatorLinear_physicalScalarCoordinates]
  obtain ⟨hv, hd⟩ := hq v hvX hvD
  have hf := (contDiff_retainedNumeratorProfile ha R z).differentiable
    (by norm_num) (retainedXLinear v)
  have hg := (inversePowerProfile_hasDerivAt z.powers.j
    (hδ.trans_le hvD.1).ne').differentiableAt
  have hdiff := (retainedScalarProduct_hasFDerivAt v q.differentiableAt
    r'.differentiableAt).differentiableAt.sub
      (retainedScalarProduct_hasFDerivAt v hf hg).differentiableAt
  have hdir := physicalScalarApproximation_direction_le ε ((d : ℝ) / 2) t r y e he
    hdiff hη.le hd
  rw [physicalFixedRetainedProduct_eq_scalar ε a t R ht r hr z]
  exact ⟨hv, hdir⟩

end HighDimensionalNeumannPolya
