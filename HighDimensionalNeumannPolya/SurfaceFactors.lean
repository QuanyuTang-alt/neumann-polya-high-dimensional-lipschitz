module

public import HighDimensionalNeumannPolya.SurfaceCosts
public import HighDimensionalNeumannPolya.TailHeatSet

/-! Split the remaining spatial factor evenly on the two sides
of the Hilbert--Schmidt pairing. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {q : ℝ} {Ω : Opens (Point d)}
open scoped ContDiff FourierTransform
namespace SurfaceBand
variable (Ω : Opens (Point d)) (hf : volume (Ω : Set (Point d)) < (∞:ℝ≥0∞))

def U := fourierConjugateSymbol (symbol Ω hf)

def cap : BoundedSymbol (Point d) where
  symbol := (Ω : Set (Point d)).indicator (fun x => (Real.sqrt (1-step Ω hf x) : ℂ))
  measurable := (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (continuous_const.sub (smooth Ω hf).continuous))).measurable.indicator Ω.isOpen.measurableSet
  bound := 1
  norm_le x := by
    by_cases h : x ∈ (Ω : Set (Point d))
    · rw [indicator_of_mem h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
        NNReal.coe_one]
      exact Real.sqrt_le_one.mpr (sub_le_self _ (mem Ω hf x).1)
    simp [h]

def V := fourierConjugateSymbol (cap Ω hf)

theorem cap_real (x : Point d) : (starRingEnd ℂ) ((cap Ω hf).symbol x) = (cap Ω hf).symbol x := by
  by_cases h : x ∈ (Ω : Set (Point d)) <;> simp [cap,h]

theorem cap_le (x : Point d) :
    ‖(cap Ω hf).symbol x‖ ^ 2 ≤ ‖(changeSymbol Ω hf).symbol x‖ := by
  by_cases h : x ∈ (Ω : Set (Point d))
  · have hm := (mem Ω hf x).2
    simp only [cap,indicator_of_mem h,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (sub_nonneg.mpr hm),changeSymbol,boundedSymbolSub,symbol,positionSymbol]
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hm)]
    linarith
  simp [cap,h]

theorem cap_int :
    Integrable (fun x => ‖(cap Ω hf).symbol x‖ ^ 2) ∧
      (∫ x, ‖(cap Ω hf).symbol x‖ ^ 2) ≤ 512 * surfaceVolume Ω hf := by
  have hi := (change_cost Ω hf).1.norm
  have hc : Integrable (fun x => ‖(cap Ω hf).symbol x‖ ^ 2) := by
    apply hi.mono' (((cap Ω hf).measurable.norm.pow_const 2).aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact cap_le Ω hf x
  exact ⟨hc,(integral_mono hc hi (cap_le Ω hf)).trans (change_cost Ω hf).2⟩

theorem cap_mem : MemLp (cap Ω hf).symbol 2 volume :=
  (memLp_two_iff_integrable_sq_norm (cap Ω hf).measurable.aestronglyMeasurable).mpr
    (cap_int Ω hf).1

theorem spatial_sub (a b : BoundedSymbol (Point d)) :
    fourierConjugateSymbol (boundedSymbolSub a b) =
      fourierConjugateSymbol a - fourierConjugateSymbol b := by
  ext1 f
  rw [sub_apply,fourierConjugateSymbol_apply,fourierConjugateSymbol_apply,
    fourierConjugateSymbol_apply,boundedSymbolSub_operator,sub_apply,fourier_sub]

theorem spatial_eq (a b : BoundedSymbol (Point d)) (he : ∀ x, a.symbol x = b.symbol x) :
    fourierConjugateSymbol a = fourierConjugateSymbol b := by
  unfold fourierConjugateSymbol
  rw [BoundedSymbol.operator_eq_of_symbol_eq a volume b he]

theorem restrict_V : positionProjection Ω * V Ω hf = V Ω hf := by
  change fourierConjugateSymbol (positionSymbol Ω) * _ = _
  rw [V,spatial_symbol_mul]
  apply spatial_eq
  intro x
  by_cases h : x ∈ (Ω : Set (Point d)) <;> simp [cap,positionSymbol,boundedSymbolMul,h]

theorem cover : positionProjection Ω * (1-U Ω hf) = V Ω hf * V Ω hf := by
  change fourierConjugateSymbol (positionSymbol Ω) * _ = _
  rw [mul_sub,mul_one,U,V,spatial_symbol_mul,spatial_symbol_mul,← spatial_sub]
  apply spatial_eq
  intro x
  by_cases h : x ∈ (Ω : Set (Point d))
  · simp only [cap,positionSymbol,boundedSymbolMul,boundedSymbolSub,symbol,
      indicator_of_mem h,one_mul,← sq,← Complex.ofReal_pow,
      Real.sq_sqrt (sub_nonneg.mpr (mem Ω hf x).2),Complex.ofReal_sub,Complex.ofReal_one]
  simp [cap,positionSymbol,boundedSymbolMul,boundedSymbolSub,h]

end SurfaceBand
end HighDimensionalNeumannPolya
