module

public import HighDimensionalNeumannPolya.AngularCountRow
public import HighDimensionalNeumannPolya.AdmissibleGridLaw
public import HighDimensionalNeumannPolya.FixedClassicalThreshold
public import HighDimensionalNeumannPolya.TrialBand

/-! Strict classical counts in each angular row. -/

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
variable {a : ℝ}
open FrozenTrial
namespace AngularCountRow
variable (D : AngularCountRow d) (p : OrdinaryFrozenParameters d ε)

def value (a t : ℝ) (ξ : Point d) :=
  D.b (physicalMomentum ξ) ^ 2 * fixedClassicalValue ε a t p.2.val p.1.val ξ

def test (a t l : ℝ) (ξ : Point d) := scalarBoundaryCount (D.value p a t ξ) l
def classicalCount (a t l : ℝ) := ∫ ξ, D.test p a t l ξ

theorem measurable_test (ε : ℝ≥0) (a t l : ℝ) :
    Measurable (fun z : OrdinaryFrozenParameters d ε × Point d => D.test z.1 a t l z.2) := by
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
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_lt measurable_const
    (hb.measurable.mul ((((continuous_const.mul hx).mul (hk.pow 2)).sub
      ((hk.pow 2).pow 2)).measurable.mul (ht.pow_const 2)))

theorem test_integrable (ha : 0 < a) (t : ℝ) (hl : 0 ≤ l) :
    Integrable (D.test p a t l) ∧
      ‖D.classicalCount p a t l‖ ≤ volume.real (trialBand (d:=d) ε t) := by
  let A := trialBand (d:=d) ε t
  have hm := trialBand_measurable (d:=d) ε t
  have hi : Integrable (A.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff hm).2 (integrableOn_const (trialBand_compact ε t).measure_lt_top.ne)
  have hb (ξ : Point d) : ‖D.test p a t l ξ‖ ≤ A.indicator (fun _ => (1:ℝ)) ξ := by
    by_cases hξ : ξ ∈ A
    · rw [indicator_of_mem hξ,test,scalarBoundaryCount]
      split <;> simp
    have hx := (not_le.mp ((trialBand_iff ε t ξ).not.mp hξ)).le
    simp [indicator_of_notMem hξ,test,scalarBoundaryCount,value,fixedClassicalValue,
      cutoffM,cutoffH,cutoffRoot_zero ha (hx.trans (by positivity)),hl.not_gt]
  refine ⟨hi.mono' (((D.measurable_test ε a t l).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable) (Eventually.of_forall hb),?_⟩
  rw [classicalCount,← setIntegral_one_eq_measureReal,← integral_indicator hm]
  exact norm_integral_le_of_norm_le hi (Eventually.of_forall hb)

theorem classical_integrable (hε : 0 < (ε:ℝ)) (ha : 0 < a) (t : ℝ) (hl : 0 ≤ l) :
    Integrable (fun p => D.classicalCount p a t l) (admissibleLaw d ε) := by
  let := admissibleLaw_probability d hε
  exact (integrable_const _).mono'
    ((D.measurable_test ε a t l).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (Eventually.of_forall fun p => (D.test_integrable p ha t hl).2)

end AngularCountRow
end HighDimensionalNeumannPolya
