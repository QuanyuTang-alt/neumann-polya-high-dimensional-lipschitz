module

public import HighDimensionalNeumannPolya.OriginalSquareOperatorClass
public import HighDimensionalNeumannPolya.WholeSpaceSelfAdjoint
public import HighDimensionalNeumannPolya.TraceSpace

/-!
The parameter-independent numerator from the signed angular argument:
Z = (x k) P k + k P (x k) - k P h P k + k L k.
Neither the translation r nor the central coefficient l occurs in Z.
The squared displacement term is the literal supported double
commutator, has trace class, and has exactly zero trace.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def originalSignedProductSymbol (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (m n : ℕ) : BoundedSymbol (Point d) :=
  frozenFixedProductBoundedSymbol ε a ha t 0 ht (by norm_num)
    (0 : Point d) (fun i => by
      simp only [PiLp.zero_apply, abs_zero]
      exact mul_nonneg ε.coe_nonneg (decayWeight_pos i.val).le) m n 0

theorem originalSignedProductSymbol_symbol (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (m n : ℕ) (ξ : Point d) :
    (originalSignedProductSymbol ε ha ht m n).symbol ξ =
      (frozenXSymbol ε ((d : ℝ) / 2) t ξ ^ m *
        frozenRootSymbol ε a t ξ ^ (n + 1) : ℝ) := by
  rw [originalSignedProductSymbol, frozenFixedProductBoundedSymbol_symbol]
  simp only [pow_zero, mul_one]

theorem originalSignedProductSymbol_eq_fixed (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (m n : ℕ) :
    (originalSignedProductSymbol ε ha ht m n).operator volume =
      (fixedProductWordSymbol ε a ha t l ht hl r hr ⟨m, n, 0⟩).operator volume := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  rw [originalSignedProductSymbol_symbol]
  simp only [fixedProductWordSymbol, frozenFixedProductBoundedSymbol_symbol,
    pow_zero, mul_one]

theorem originalSignedProductSymbol_frozenSupported (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (m n : ℕ) (ξ : Point d)
    (hξ : frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0) :
    (originalSignedProductSymbol ε ha ht m n).symbol ξ = 0 := by
  rw [originalSignedProductSymbol_symbol]
  have hk : frozenRootSymbol ε a t ξ = 0 :=
    FrozenTrial.cutoffRoot_zero ha (hξ.le.trans (by positivity))
  simp only [hk, zero_pow (Nat.succ_ne_zero n), mul_zero, Complex.ofReal_zero]

theorem originalSignedProductSymbol_real (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (m n : ℕ) (ξ : Point d) :
    (starRingEnd ℂ) ((originalSignedProductSymbol ε ha ht m n).symbol ξ) =
      (originalSignedProductSymbol ε ha ht m n).symbol ξ := by
  rw [originalSignedProductSymbol_symbol]
  exact Complex.conj_ofReal _

theorem originalSignedProductSymbol_selfAdjoint (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (m n : ℕ) :
    IsSelfAdjoint ((originalSignedProductSymbol (d := d) ε ha ht m n).operator volume) :=
  BoundedSymbol.operator_selfAdjoint _ volume
    (originalSignedProductSymbol_real ε ha ht m n)

def originalSignedDisplacement (Ω : Opens (Point d)) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) : FreeL2 d →L[ℂ] FreeL2 d :=
  (originalSignedProductSymbol ε ha ht 0 0).operator volume *
    shellDoubleCommutator Ω (supportedMomentumShellTime (d := d) ε t) *
      (originalSignedProductSymbol ε ha ht 0 0).operator volume

theorem originalSignedDisplacement_trace_zero (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) :
    IsTraceClass (originalSignedDisplacement Ω ε ha ht) ∧
      operatorTrace (originalSignedDisplacement Ω ε ha ht) = 0 :=
  frozenSupported_squareSandwich_trace_zero Ω hfinite ε t _ _
    (originalSignedProductSymbol_frozenSupported ε ha ht 0 0)
    (originalSignedProductSymbol_frozenSupported ε ha ht 0 0)

theorem originalSignedDisplacement_selfAdjoint (Ω : Opens (Point d))
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IsSelfAdjoint (originalSignedDisplacement Ω ε ha ht) :=
  (shellDoubleCommutator_selfAdjoint Ω _).conjugate_self
    (originalSignedProductSymbol_selfAdjoint ε ha ht 0 0)

def originalSignedNumerator (Ω : Opens (Point d)) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) : FreeL2 d →L[ℂ] FreeL2 d :=
  threeWeightNumerator (positionProjection Ω)
    ((originalSignedProductSymbol ε ha ht 0 0).operator volume)
    ((originalSignedProductSymbol ε ha ht 1 0).operator volume)
    ((originalSignedProductSymbol ε ha ht 0 1).operator volume)
    (originalSignedDisplacement Ω ε ha ht)

theorem originalSignedNumerator_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) :
    IsTraceClass (originalSignedNumerator Ω ε ha ht) :=
  frozenSupported_threeWeightNumerator_isTraceClass Ω hfinite ε t _ _ _ _
    (originalSignedProductSymbol_frozenSupported ε ha ht 0 0)
    (originalSignedProductSymbol_frozenSupported ε ha ht 1 0)
    (originalSignedProductSymbol_real ε ha ht 0 0)
    (originalSignedDisplacement_trace_zero Ω hfinite ε ha ht).1

theorem originalSignedNumerator_selfAdjoint (Ω : Opens (Point d))
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IsSelfAdjoint (originalSignedNumerator Ω ε ha ht) :=
  threeWeightNumerator_selfAdjoint (positionProjection_selfAdjoint Ω)
    (originalSignedProductSymbol_selfAdjoint ε ha ht 0 0)
    (originalSignedProductSymbol_selfAdjoint ε ha ht 1 0)
    (originalSignedProductSymbol_selfAdjoint ε ha ht 0 1)
    (originalSignedDisplacement_selfAdjoint Ω ε ha ht)

def originalSignedTraceNumerator (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) : TraceOperator (FreeL2 d) (FreeL2 d) :=
  ⟨originalSignedNumerator Ω ε ha ht,
    originalSignedNumerator_isTraceClass Ω hfinite ε ha ht⟩

@[simp] theorem originalSignedTraceNumerator_operator (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) :
    (originalSignedTraceNumerator Ω hfinite ε ha ht).operator =
      originalSignedNumerator Ω ε ha ht := rfl

end HighDimensionalNeumannPolya
