module

public import HighDimensionalNeumannPolya.WeakUpperCount
public import HighDimensionalNeumannPolya.FrameWeakOperators
public import HighDimensionalNeumannPolya.AngularBalance

/-! Joint measurability of the strict count in all four variables
(translation, central penalty, frame, threshold). -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {ε : ℝ≥0} {t l : ℝ} {A : Set (Point d)}
  {R : ℕ → Quadrature A}
open FrozenTrial
theorem AngularCountRow.value_measurable (D : AngularCountRow d) (ε : ℝ≥0) (a t : ℝ) :
    Measurable (fun z : OrdinaryFrozenParameters d ε × Point d => D.value z.1 a t z.2) := by
  have hx := (frozenXSymbol_continuous (d:=d) ε ((d:ℝ)/2) t).comp
    (continuous_snd (X:=OrdinaryFrozenParameters d ε))
  have hk := (cutoffRoot_continuous a).comp hx
  have hm : Continuous (fun z : OrdinaryFrozenParameters d ε × Point d => physicalMomentum z.2) :=
    by unfold physicalMomentum; fun_prop
  have hd : Continuous (fun z : OrdinaryFrozenParameters d ε × Point d =>
      frozenDSymbol ε t z.1.1.val z.2) := by
    have hr := regularization_continuous (d:=d) ε
    unfold frozenDSymbol
    fun_prop
  have hb := (D.smooth.continuous.comp hm).pow 2
  have hv := (contDiff_physicalCentralCutoff ((d:ℝ)/2)).continuous.comp hm
  have hl : Continuous (fun z : OrdinaryFrozenParameters d ε × Point d => z.1.2.val) := by fun_prop
  have ht := ((hd.pow 2).add (hl.mul hv)).sqrt.measurable.inv
  exact (hb.measurable.mul ((((continuous_const.mul hx).mul (hk.pow 2)).sub
      ((hk.pow 2).pow 2)).measurable.mul (ht.pow_const 2)))

namespace NormalizedDomain
variable (X : NormalizedDomain) {a u v : ℝ} (ε : ℝ≥0) (ha : 0 < a) (ht : 0 < t)
  (p : OrdinaryFrozenParameters X.d ε) (U : OrthogonalFrame X.d)

def unity : GridSource X.d where
  Ω := X.Ω.domain
  fin := X.Ω.volume_lt_top
  L := 0
  nonneg := le_rfl
  f _ := 1
  cut := {constantCutoff_admissible X.Ω.domain with defect_le := by simp [spatialCutoffDefect]}

theorem frameOperator_eq : X.frameOperator ε ha ht p U =
    normalizedRow ht (originalSignedNumerator (X.frameDomain U) ε ha ht) p := by
  rw [frameOperator,fixedSquareNumerator_eq_trial]
  unfold fixedCutoffTrial
  dsimp only
  rw [constantCutoff_numerator]
  rfl

def sample (s : ℝ) := upperCount (X.frameOperator ε ha ht p U) s -
  X.Ω.vol * (originalRow X.d).classicalCount p a t s

theorem sample_eq {s : ℝ} (hs : 1/2 ≤ s) :
    X.sample ε ha ht p U s = (X.frameDistribution ε ha ht p U).count s := by
  obtain ⟨n,hn,he⟩ := X.frameDistribution_strict ε ha ht p U hs
  rw [sample,originalRow,AngularCountRow.central_classical p a ht s,he,upperCount,hn,
    ENat.toNat_natCast]
  rfl

variable {Y : Type*} [MeasurableSpace Y] {f : Y → OrdinaryFrozenParameters X.d ε}
  {g : Y → OrthogonalFrame X.d} {s : Y → ℝ}

theorem frameOperator_weak (hf : Measurable f) (hg : Measurable g) :
    WeaklyMeasurableOperators (fun y => X.frameOperator ε ha ht (f y) (g y)) := by
  simp_rw [frameOperator_eq]
  have hw := (weak_frozen_inverse X.d ε ht).comp hf
  exact (hw.mul ((weak_signed_frame X.Ω.domain ε ha ht).comp hg)).mul hw

set_option maxHeartbeats 600000 in
theorem sample_measurable (hf : Measurable f) (hg : Measurable g)
    (hm : Measurable s) (hs : ∀ y, 1/2 ≤ s y) :
    Measurable (fun y => X.sample ε ha ht (f y) (g y) (s y)) := by
  apply Measurable.sub ((X.frameOperator_weak ε ha ht hf hg).upper
    (fun _ => X.frameOperator_self _ _ _ _ _) (fun _ => X.frameOperator_trace _ _ _ _ _)
    hm (fun y => lt_of_lt_of_le (by norm_num) (hs y)))
  apply Measurable.const_mul
  have h : Measurable (fun z : Y × Point X.d =>
      (originalRow X.d).test (f z.1) a t (s z.1) z.2) := by
    apply Measurable.ite _ measurable_const measurable_const
    have hf' : Measurable (fun z : Y × Point X.d => (f z.1,z.2)) :=
      (hf.comp measurable_fst).prodMk measurable_snd
    exact measurableSet_lt (hm.comp measurable_fst)
      (((originalRow X.d).value_measurable ε a t).comp hf')
  exact h.stronglyMeasurable.integral_prod_right'.measurable

end NormalizedDomain
end HighDimensionalNeumannPolya
