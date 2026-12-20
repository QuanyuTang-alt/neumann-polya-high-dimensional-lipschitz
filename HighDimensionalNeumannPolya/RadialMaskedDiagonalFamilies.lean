module

public import HighDimensionalNeumannPolya.RadialSourceMask

/-!
Inserting the smooth source mask preserves the entire diagonal family,
at every complex parameter. The classical numerator is also unchanged.
These identities allow raw angular weights to be used without asserting
that those angular weights themselves have radial source support.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

section Algebra

variable {A : Type*} [Ring A]

theorem sourceMasked_sandwich_eq (E W Z : A)
    (hEW : E * W = W * E) (hEZ : E * Z = Z) (hZE : Z * E = Z) :
    (E * W) * Z * (E * W) = W * Z * W := by
  calc
    _ = (W * E) * Z * (E * W) := by rw [hEW]
    _ = W * (E * Z) * (E * W) := by simp only [mul_assoc]
    _ = W * Z * (E * W) := by rw [hEZ]
    _ = W * (Z * E) * W := by simp only [mul_assoc]
    _ = _ := by rw [hZE]

theorem finiteDiagonal_mul_sourceMask {ι : Type*} (E Z : A) (s : Finset ι)
    (v : ι → A) (hZ : Z * E = Z) (hv : ∀ n ∈ s, v n * E = E * v n) :
    finiteDiagonalConjugation s v Z * E = finiteDiagonalConjugation s v Z := by
  simp only [finiteDiagonalConjugation, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [mul_assoc, hv n hn, ← mul_assoc, mul_assoc (v n) Z E, hZ]

end Algebra

section CompactMultipliers

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]

theorem localizedCompactMultiplier_mul_symbol (μ : Measure α)
    (s : Set α) (hs : MeasurableSet s) (m b : BoundedSymbol α) (f : s →ᵇ ℂ) :
    localizedCompactMultiplier μ s hs (boundedSymbolMul m b) f =
      m.operator μ * localizedCompactMultiplier μ s hs b f := by
  change (boundedSymbolMul m b).operator μ * (compactExtensionSymbol s hs f).operator μ =
    m.operator μ * (b.operator μ * (compactExtensionSymbol s hs f).operator μ)
  rw [boundedSymbolMul_operator, mul_assoc]

theorem boundedSymbol_commutes_localizedCompactMultiplier (μ : Measure α)
    (s : Set α) (hs : MeasurableSet s) (m b : BoundedSymbol α) (f : s →ᵇ ℂ) :
    m.operator μ * localizedCompactMultiplier μ s hs b f =
      localizedCompactMultiplier μ s hs b f * m.operator μ := by
  change m.operator μ * (b.operator μ * (compactExtensionSymbol s hs f).operator μ) =
    (b.operator μ * (compactExtensionSymbol s hs f).operator μ) * m.operator μ
  rw [← mul_assoc, boundedSymbol_operator_mul_comm μ m b, mul_assoc,
    boundedSymbol_operator_mul_comm μ m (compactExtensionSymbol s hs f), ← mul_assoc]

end CompactMultipliers

variable {d : ℕ} {ι : Type*}

def radialMaskedSymbol (ε : ℝ≥0) (a t : ℝ) (b : BoundedSymbol (Point d)) :
    BoundedSymbol (Point d) :=
  boundedSymbolMul (radialSourceMaskSymbol ε a t) b

theorem radialMaskedSymbol_source (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a)
    (b : BoundedSymbol (Point d)) (ξ : Point d)
    (hξ : frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0) :
    (radialMaskedSymbol ε a t b).symbol ξ = 0 := by
  change (physicalRadialSourceMask ε a t (physicalMomentum ξ) : ℂ) * b.symbol ξ = 0
  rw [physicalRadialSourceMask_zero ε ha _ (by rwa [physicalXSymbol_physicalMomentum]),
    Complex.ofReal_zero, zero_mul]

theorem radialMaskedSymbol_real (ε : ℝ≥0) (a t : ℝ)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ) (ξ : Point d) :
    (starRingEnd ℂ) ((radialMaskedSymbol ε a t b).symbol ξ) =
      (radialMaskedSymbol ε a t b).symbol ξ := by
  change (starRingEnd ℂ)
    ((physicalRadialSourceMask ε a t (physicalMomentum ξ) : ℂ) * b.symbol ξ) = _
  rw [map_mul, Complex.conj_ofReal, hb]
  rfl

theorem radialMaskedSymbol_ne_zero {ε : ℝ≥0} {a t : ℝ}
    {b : BoundedSymbol (Point d)} {ξ : Point d}
    (hξ : (radialMaskedSymbol ε a t b).symbol ξ ≠ 0) : b.symbol ξ ≠ 0 :=
  (mul_ne_zero_iff.mp hξ).2

theorem ordinaryDiagonalAnalyticFamily_radialMask_eq
    (Z : TraceOperator (FreeL2 d) (FreeL2 d))
    (ε : ℝ≥0) (a t l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ)
    (hleft : (radialSourceMaskSymbol ε a t).operator volume * Z.operator = Z.operator)
    (hright : Z.operator * (radialSourceMaskSymbol ε a t).operator volume = Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (b : BoundedSymbol (Point d)) (z : ℂ) :
    ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ (radialMaskedSymbol ε a t b) z =
      ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b z := by
  apply TraceOperator.ext
  change ordinaryLocalizedAnalyticFamily ε t l r j σ (radialMaskedSymbol ε a t b) z *
      (diagonalTraceNumerator Z s v).operator *
        ordinaryLocalizedAnalyticFamily ε t l r j σ (radialMaskedSymbol ε a t b) z =
    ordinaryLocalizedAnalyticFamily ε t l r j σ b z *
      (diagonalTraceNumerator Z s v).operator *
        ordinaryLocalizedAnalyticFamily ε t l r j σ b z
  simp only [ordinaryLocalizedAnalyticFamily, radialMaskedSymbol,
    localizedCompactMultiplier_mul_symbol]
  apply sourceMasked_sandwich_eq
  · exact boundedSymbol_commutes_localizedCompactMultiplier _ _ _ _ _ _
  · exact sourceMask_mul_finiteDiagonal _ _ s _ hleft
      (fun n _ => boundedSymbol_operator_mul_comm volume _ (v n))
  · exact finiteDiagonal_mul_sourceMask _ _ s _ hright
      (fun n _ => boundedSymbol_operator_mul_comm volume (v n) _)

theorem centralDiagonalAnalyticFamily_radialMask_eq
    (Z : TraceOperator (FreeL2 d) (FreeL2 d))
    (ε : ℝ≥0) (a t : ℝ) (r : Point d)
    (hleft : (radialSourceMaskSymbol ε a t).operator volume * Z.operator = Z.operator)
    (hright : Z.operator * (radialSourceMaskSymbol ε a t).operator volume = Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (b : BoundedSymbol (Point d)) (z : ℂ) :
    centralDiagonalAnalyticFamily Z s v ε t r (radialMaskedSymbol ε a t b) z =
      centralDiagonalAnalyticFamily Z s v ε t r b z := by
  apply TraceOperator.ext
  change centralLocalizedAnalyticFamily ε t r (radialMaskedSymbol ε a t b) z *
      (diagonalTraceNumerator Z s v).operator *
        centralLocalizedAnalyticFamily ε t r (radialMaskedSymbol ε a t b) z =
    centralLocalizedAnalyticFamily ε t r b z *
      (diagonalTraceNumerator Z s v).operator * centralLocalizedAnalyticFamily ε t r b z
  simp only [centralLocalizedAnalyticFamily, radialMaskedSymbol,
    localizedCompactMultiplier_mul_symbol]
  apply sourceMasked_sandwich_eq
  · exact boundedSymbol_commutes_localizedCompactMultiplier _ _ _ _ _ _
  · exact sourceMask_mul_finiteDiagonal _ _ s _ hleft
      (fun n _ => boundedSymbol_operator_mul_comm volume _ (v n))
  · exact finiteDiagonal_mul_sourceMask _ _ s _ hright
      (fun n _ => boundedSymbol_operator_mul_comm volume (v n) _)

theorem angularBoundedSymbol_sourceMasked_eq (ε : ℝ≥0) (a t : ℝ)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1) :
    (angularBoundedSymbol (sourceMaskedAngularWeight ε a t b)
      (sourceMaskedAngularWeight_contDiff ε a t hb)
      (sourceMaskedAngularWeight_abs_le ε a t hv)).operator volume =
    (radialMaskedSymbol ε a t (angularBoundedSymbol b hb hv)).operator volume :=
  BoundedSymbol.operator_eq_of_symbol_eq _ volume _ (fun ξ => by
    change ((physicalRadialSourceMask ε a t (physicalMomentum ξ) *
      b (physicalMomentum ξ) : ℝ) : ℂ) =
      (physicalRadialSourceMask ε a t (physicalMomentum ξ) : ℂ) *
        (b (physicalMomentum ξ) : ℂ)
    exact Complex.ofReal_mul _ _)

theorem physicalSignedScalarNumerator_radialMask (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (y : Point d) :
    physicalRadialSourceMask ε a t y ^ 2 * physicalSignedScalarNumerator ε a t y =
      physicalSignedScalarNumerator ε a t y := by
  by_cases hy : a / 2 ≤ physicalXSymbol ε ((d : ℝ) / 2) t y
  · rw [physicalRadialSourceMask_one ε ha _ hy, one_pow, one_mul]
  · have hk : physicalRootSymbol ε a t y = 0 :=
      FrozenTrial.cutoffRoot_zero ha (le_of_not_ge hy)
    simp only [physicalSignedScalarNumerator, physicalSourceH, hk, zero_pow (by decide : 2 ≠ 0),
      mul_zero, sub_self]

theorem ordinaryScalarBoundaryValue_sourceMasked (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ)
    (b : Point d → ℝ) (x : ℝ) (ξ : Point d) :
    ordinaryScalarBoundaryValue ε a t l r j σ (sourceMaskedAngularWeight ε a t b) x ξ =
      ordinaryScalarBoundaryValue ε a t l r j σ b x ξ := by
  unfold ordinaryScalarBoundaryValue sourceMaskedAngularWeight
  rw [mul_pow, mul_comm (_ ^ 2) (b _ ^ 2), mul_assoc,
    physicalSignedScalarNumerator_radialMask ε ha]

theorem centralScalarBoundaryValue_sourceMasked (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (r : Point d) (b : Point d → ℝ) (x : ℝ) (ξ : Point d) :
    centralScalarBoundaryValue ε a t r (sourceMaskedAngularWeight ε a t b) x ξ =
      centralScalarBoundaryValue ε a t r b x ξ := by
  unfold centralScalarBoundaryValue sourceMaskedAngularWeight
  rw [mul_pow, mul_comm (_ ^ 2) (b _ ^ 2), mul_assoc,
    physicalSignedScalarNumerator_radialMask ε ha]

end HighDimensionalNeumannPolya
