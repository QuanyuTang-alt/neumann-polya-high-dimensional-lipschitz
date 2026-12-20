module

public import HighDimensionalNeumannPolya.Heat
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
Bounded measurable complex multiplication operators on actual `L²`
spaces. The construction works for arbitrary measures; the symbols and
their pointwise representatives remain explicit.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

variable {α : Type*} [MeasurableSpace α]

structure BoundedSymbol (α : Type*) [MeasurableSpace α] where
  symbol : α → ℂ
  measurable : Measurable symbol
  bound : ℝ≥0
  norm_le : ∀ x, ‖symbol x‖ ≤ bound

namespace BoundedSymbol

variable (m : BoundedSymbol α) (μ : Measure α)

theorem memLp (f : Lp ℂ 2 μ) :
    MemLp (fun x => m.symbol x * f x) 2 μ := by
  apply (Lp.memLp f).of_le_mul (c := m.bound)
  · exact m.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  · exact Filter.Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (m.norm_le x) (norm_nonneg _)

def applyL2 (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (m.memLp μ f).toLp _

theorem applyL2_coeFn (f : Lp ℂ 2 μ) :
    m.applyL2 μ f =ᵐ[μ] fun x => m.symbol x * f x :=
  (m.memLp μ f).coeFn_toLp

theorem applyL2_add (f g : Lp ℂ 2 μ) :
    m.applyL2 μ (f + g) = m.applyL2 μ f + m.applyL2 μ g := by
  apply Lp.ext
  filter_upwards [m.applyL2_coeFn μ (f + g), m.applyL2_coeFn μ f,
    m.applyL2_coeFn μ g, Lp.coeFn_add f g,
    Lp.coeFn_add (m.applyL2 μ f) (m.applyL2 μ g)] with x hfg hf hg ha hb
  rw [hfg, ha, hb]
  change m.symbol x * (f x + g x) = _
  rw [mul_add, ← hf, ← hg]
  rfl

theorem applyL2_smul (c : ℂ) (f : Lp ℂ 2 μ) :
    m.applyL2 μ (c • f) = c • m.applyL2 μ f := by
  apply Lp.ext
  filter_upwards [m.applyL2_coeFn μ (c • f), m.applyL2_coeFn μ f,
    Lp.coeFn_smul c f, Lp.coeFn_smul c (m.applyL2 μ f)] with x hcf hf ha hb
  rw [hcf, ha, hb]
  change m.symbol x * (c * f x) = c * m.applyL2 μ f x
  rw [hf]
  ring

theorem norm_applyL2_le (f : Lp ℂ 2 μ) :
    ‖m.applyL2 μ f‖ ≤ (m.bound : ℝ) * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [m.applyL2_coeFn μ f] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (m.norm_le x) (norm_nonneg _)

def operator : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := m.applyL2 μ
      map_add' := m.applyL2_add μ
      map_smul' := m.applyL2_smul μ }
    m.bound (m.norm_applyL2_le μ)

theorem operator_coeFn (f : Lp ℂ 2 μ) :
    m.operator μ f =ᵐ[μ] fun x => m.symbol x * f x :=
  m.applyL2_coeFn μ f

theorem norm_operator_le : ‖m.operator μ‖ ≤ m.bound :=
  ContinuousLinearMap.opNorm_le_bound _ m.bound.coe_nonneg (m.norm_applyL2_le μ)

theorem operator_eq_of_symbol_eq (n : BoundedSymbol α)
    (h : ∀ x, m.symbol x = n.symbol x) : m.operator μ = n.operator μ := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [m.operator_coeFn μ f, n.operator_coeFn μ f] with x hm hn
  rw [hm, hn, h x]

def conjugate : BoundedSymbol α where
  symbol := fun x => (starRingEnd ℂ) (m.symbol x)
  measurable := Complex.continuous_conj.measurable.comp m.measurable
  bound := m.bound
  norm_le x := by simpa only [Complex.norm_conj] using m.norm_le x

theorem inner_operator (f g : Lp ℂ 2 μ) :
    ⟪m.operator μ f, g⟫_ℂ = ⟪f, m.conjugate.operator μ g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [m.operator_coeFn μ f, m.conjugate.operator_coeFn μ g] with x hf hg
  rw [hf, hg]
  simp only [RCLike.inner_apply, conjugate, map_mul]
  ring

theorem adjoint_operator : (m.operator μ).adjoint = m.conjugate.operator μ := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right, ← m.inner_operator μ f g]

theorem operator_selfAdjoint (h : ∀ x, (starRingEnd ℂ) (m.symbol x) = m.symbol x) :
    IsSelfAdjoint (m.operator μ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  change ⟪m.operator μ f, g⟫_ℂ = ⟪f, m.operator μ g⟫_ℂ
  rw [m.inner_operator μ]
  have he : m.conjugate.operator μ = m.operator μ :=
    m.conjugate.operator_eq_of_symbol_eq μ m h
  rw [he]

theorem norm_operator_apply_of_unit (h : ∀ x, ‖m.symbol x‖ = 1) (f : Lp ℂ 2 μ) :
    ‖m.operator μ f‖ = ‖f‖ := by
  apply le_antisymm
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [m.operator_coeFn μ f] with x hx
    rw [hx, norm_mul, h x, one_mul]
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [m.operator_coeFn μ f] with x hx
    rw [hx, norm_mul, h x, one_mul]

theorem inner_operator_of_unit (h : ∀ x, ‖m.symbol x‖ = 1) (f g : Lp ℂ 2 μ) :
    ⟪m.operator μ f, m.operator μ g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [m.operator_coeFn μ f, m.operator_coeFn μ g] with x hf hg
  rw [hf, hg]
  have hu : (starRingEnd ℂ) (m.symbol x) * m.symbol x = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h x]
    norm_num
  simp only [RCLike.inner_apply, map_mul]
  calc
    _ = ((starRingEnd ℂ) (m.symbol x) * m.symbol x) *
        ((starRingEnd ℂ) (f x) * g x) := by ring
    _ = _ := by rw [hu, one_mul]; ring

end BoundedSymbol

end HighDimensionalNeumannPolya
