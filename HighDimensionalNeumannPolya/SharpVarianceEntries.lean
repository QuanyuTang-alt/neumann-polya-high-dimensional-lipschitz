module

public import HighDimensionalNeumannPolya.SharpDoubleSign
public import HighDimensionalNeumannPolya.SharpVarianceGain

/-! Diagonal form of the variance and its lower spectral tail. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)}

def sharpBasis (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) :
    TraceEigenbasis (sharpC Ω) :=
  (sharpC_isTraceClass Ω hfinite).eigenbasis (sharpC_positive Ω).isSelfAdjoint

namespace TraceEigenbasis

variable (e : TraceEigenbasis (sharpC Ω))

def varianceEntry (i : e.ι) : ℝ :=
  realDiagonal (sharpC Ω * (sharpX d - sharpC Ω)) (e.b i)

theorem varianceEntry_eq (i : e.ι) :
    e.varianceEntry i = e.val i * (realDiagonal (sharpX d) (e.b i) - e.val i) := by
  rw [varianceEntry, realDiagonal_mul_of_eigen_left (sharpC_positive Ω).isSymmetric
    (e.eigen i), realDiagonal_sub, e.diagonal]

theorem varianceEntry_nonneg (i : e.ι) : 0 ≤ e.varianceEntry i := by
  rw [varianceEntry, realDiagonal_mul_of_eigen_left (sharpC_positive Ω).isSymmetric (e.eigen i)]
  exact mul_nonneg (e.nonneg (sharpC_positive Ω) i)
    ((sharpX_sub_sharpC_positive Ω).re_inner_nonneg_right _)

theorem varianceEntry_zero {i : e.ι} (hi : e.val i = 0) : e.varianceEntry i = 0 := by
  rw [e.varianceEntry_eq, hi, zero_mul]

theorem varianceEntry_hasSum (hfinite : volume (Ω : Set (Point d)) < ∞) :
    HasSum e.varianceEntry (sharpVariance Ω) :=
  hasSum_realDiagonal ((sharpC_isTraceClass Ω hfinite).comp_right _) e.b

theorem diagonal_sharpZ (i : e.ι) :
    realDiagonal (sharpZ Ω) (e.b i) =
      e.val i ^ 2 + 2 * e.varianceEntry i +
        realDiagonal (momentumDoubleCommutator 0 (sharpC Ω)) (e.b i) := by
  rw [sharpZ_eq, realDiagonal_add, realDiagonal_sub, realDiagonal_add,
    realDiagonal_mul_of_eigen_right (e.eigen i),
    realDiagonal_mul_of_eigen_left (sharpC_positive Ω).isSymmetric (e.eigen i),
    realDiagonal_mul_of_eigen_left (sharpC_positive Ω).isSymmetric (e.eigen i),
    e.diagonal, e.varianceEntry_eq]
  ring

theorem summable_square (hfinite : volume (Ω : Set (Point d)) < ∞) :
    Summable (fun i => e.val i ^ 2) := by
  have h : IsTraceClass (sharpC Ω * sharpC Ω) := (sharpC_isTraceClass Ω hfinite).comp_right _
  refine (hasSum_realDiagonal h e.b).summable.congr (fun i => ?_)
  rw [realDiagonal_mul_of_eigen_right (e.eigen i), e.diagonal, sq]

/-- Low spectral part of the variance. The kernel makes zero contribution. -/
def varianceTail (q : ℝ) : ℝ := ∑' i, if e.val i ≤ q then e.varianceEntry i else 0

theorem hasSum_varianceTail (hfinite : volume (Ω : Set (Point d)) < ∞) (q : ℝ) :
    HasSum (fun i => if e.val i ≤ q then e.varianceEntry i else 0) (e.varianceTail q) := by
  refine Summable.hasSum (Summable.of_nonneg_of_le ?_ ?_ (e.varianceEntry_hasSum hfinite).summable)
  · intro i
    split; exacts [e.varianceEntry_nonneg i, le_rfl]
  · intro i
    split; exacts [le_rfl, e.varianceEntry_nonneg i]

theorem varianceTail_mono (hfinite : volume (Ω : Set (Point d)) < ∞) :
    Monotone e.varianceTail := by
  intro a b hab
  refine hasSum_le (fun i => ?_) (e.hasSum_varianceTail hfinite a) (e.hasSum_varianceTail hfinite b)
  split_ifs <;> first | exact le_rfl | exact e.varianceEntry_nonneg _ | linarith

theorem varianceTail_nonneg (q : ℝ) : 0 ≤ e.varianceTail q :=
  tsum_nonneg fun i => by split; exacts [e.varianceEntry_nonneg i, le_rfl]

end TraceEigenbasis

namespace NormalizedDomain

def tail (X : NormalizedDomain) (q : ℝ) : ℝ :=
  (sharpBasis X.Ω.domain X.Ω.volume_lt_top).varianceTail q

theorem tail_nonneg (X : NormalizedDomain) (q : ℝ) : 0 ≤ X.tail q :=
  TraceEigenbasis.varianceTail_nonneg _ q

theorem tail_mono (X : NormalizedDomain) : Monotone X.tail :=
  TraceEigenbasis.varianceTail_mono _ X.Ω.volume_lt_top

end NormalizedDomain

end HighDimensionalNeumannPolya
