module

public import HighDimensionalNeumannPolya.KernelProductTrace
public import HighDimensionalNeumannPolya.SymbolKernelRows
public import HighDimensionalNeumannPolya.WeightedCommutatorFactors
public import HighDimensionalNeumannPolya.SharpVarianceKernel

/-! Jointly measurable kernels with pointwise Hilbert rows. This
interface retains the row identities through elementary operations. -/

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

def HasHilbertRows (A : FreeL2 d →L[ℂ] FreeL2 d) (k : Point d → Point d → ℂ) : Prop :=
  Measurable (Function.uncurry k) ∧ ∃ a : Point d → FreeL2 d,
  (∀ f, A f =ᵐ[volume] fun ξ => ⟪a ξ,f⟫_ℂ) ∧
  (∀ ξ, a ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (k ξ η))

namespace HasHilbertRows
variable {A B : FreeL2 d →L[ℂ] FreeL2 d} {k l : Point d → Point d → ℂ}

theorem congr (h : HasHilbertRows A k) (he : ∀ ξ η, k ξ η = l ξ η) :
    HasHilbertRows A l :=
  (funext fun ξ => funext (he ξ) : k = l) ▸ h

theorem sub (h : HasHilbertRows A k) (g : HasHilbertRows B l) :
    HasHilbertRows (A-B) (fun ξ η => k ξ η - l ξ η) := by
  obtain ⟨hm,a,ha,hk⟩ := h
  obtain ⟨gm,b,hb,hl⟩ := g
  refine ⟨hm.sub gm,fun ξ => a ξ - b ξ,?_,?_⟩
  · intro f
    filter_upwards [ha f,hb f,Lp.coeFn_sub (A f) (B f)] with ξ h₁ h₂ h₃
    change (A f - B f) ξ = _
    rw [h₃,Pi.sub_apply,h₁,h₂,inner_sub_left]
  · intro ξ
    filter_upwards [hk ξ,hl ξ,Lp.coeFn_sub (a ξ) (b ξ)] with η h₁ h₂ h₃
    rw [h₃,Pi.sub_apply,h₁,h₂,map_sub]

theorem sandwich (h : HasHilbertRows A k) (u v : BoundedSymbol (Point d)) :
    HasHilbertRows (u.operator volume * A * v.operator volume)
      (fun ξ η => u.symbol ξ * k ξ η * v.symbol η) := by
  obtain ⟨hm,a,ha,hk⟩ := h
  rw [mul_assoc]
  exact ⟨((u.measurable.comp measurable_fst).mul hm).mul (v.measurable.comp measurable_snd),
    multiplierSandwichRow u v a,multiplierSandwich_rows u v A a ha,
    multiplierSandwichRow_coeFn u v a k hk⟩

theorem left (h : HasHilbertRows A k) (u : BoundedSymbol (Point d)) :
    HasHilbertRows (u.operator volume * A) (fun ξ η => u.symbol ξ * k ξ η) := by
  simpa only [ContinuousLinearMap.mul_def,unitSymbol_operator,ContinuousLinearMap.comp_id,
    show ∀ ξ : Point d, unitSymbol.symbol ξ = 1 from fun _ => rfl,mul_one] using
      h.sandwich u unitSymbol

theorem right (h : HasHilbertRows A k) (u : BoundedSymbol (Point d)) :
    HasHilbertRows (A * u.operator volume) (fun ξ η => k ξ η * u.symbol η) := by
  simpa only [ContinuousLinearMap.mul_def,unitSymbol_operator,ContinuousLinearMap.id_comp,
    show ∀ ξ : Point d, unitSymbol.symbol ξ = 1 from fun _ => rfl,one_mul] using
      h.sandwich unitSymbol u

theorem position (hf : volume (Ω : Set (Point d)) < ∞) :
    HasHilbertRows (positionProjection Ω) (positionKernel Ω) :=
  ⟨measurable_positionKernel_joint Ω hf,positionRow Ω hf,positionProjection_rows Ω hf,
    positionRow_conj_kernel Ω hf⟩

theorem spatial (a : BoundedSymbol (Point d)) (hi : Integrable a.symbol)
    (ha : MemLp a.symbol 2 volume) (hr : ∀ x, (starRingEnd ℂ) (a.symbol x) = a.symbol x) :
    HasHilbertRows (fourierConjugateSymbol a) (fun ξ η => 𝓕 a.symbol (ξ-η)) :=
  ⟨(continuous_fourierIntegral hi).measurable.comp (measurable_fst.sub measurable_snd),
    symbolRow a ha,fourierConjugateSymbol_rows a ha hr,symbolRow_conj_kernel a ha hi hr⟩

theorem sq (h : HasHilbertRows A k) (hs : IsHilbertSchmidt A) :
    Integrable (fun z : Point d × Point d => ‖k z.1 z.2‖^2) (volume.prod volume) ∧
    hilbertSchmidtNorm A ^ 2 =
      ∫ z : Point d × Point d, ‖k z.1 z.2‖ ^ 2 ∂volume.prod volume := by
  obtain ⟨hm,a,ha,hk⟩ := h
  exact ⟨kernel_norm_sq_integrable hs a k ha hk hm,
    (hilbertSchmidtNorm_sq A).trans (hilbertSchmidtSq_toReal_eq_integral_kernel hs a k ha hk hm)⟩

end HasHilbertRows
end HighDimensionalNeumannPolya
