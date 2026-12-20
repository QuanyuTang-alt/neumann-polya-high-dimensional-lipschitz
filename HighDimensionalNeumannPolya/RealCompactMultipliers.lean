module

public import HighDimensionalNeumannPolya.CompactMultiplierExtension
public import Mathlib.Topology.ContinuousMap.Bounded.Star

/-!
The actual localized compact multiplier is self-adjoint when its
continuous function and its fixed angular symbol are real.
The uniform principal-root extension preserves this property.
-/

@[expose] public noncomputable section

open MeasureTheory Set ComplexOrder
open scoped BoundedContinuousFunction

namespace HighDimensionalNeumannPolya

variable {α : Type*} [TopologicalSpace α]

theorem uniformPrincipalRoot_selfAdjoint (f : α →ᵇ ℂ)
    (hreal : ∀ x, star (f x) = f x) : IsSelfAdjoint (uniformPrincipalRoot f) := by
  by_cases hpos : ∀ x, 0 < (f x).re
  · rw [isSelfAdjoint_iff]
    ext x
    change star (uniformPrincipalRoot f x) = uniformPrincipalRoot f x
    rw [uniformPrincipalRoot_apply f hpos]
    have him : (f x).im = 0 := RCLike.conj_eq_iff_im.mp (hreal x)
    have hn : (0 : ℂ) ≤ f x := RCLike.nonneg_iff.mpr ⟨(hpos x).le, him⟩
    rw [Complex.sqrt_of_nonneg hn]
    exact Complex.conj_ofReal _
  · simp only [uniformPrincipalRoot, hpos, ↓reduceDIte]
    exact IsSelfAdjoint.zero _

theorem uniformInversePrincipalRoot_selfAdjoint (f : α →ᵇ ℂ)
    (hreal : ∀ x, star (f x) = f x) : IsSelfAdjoint (uniformInversePrincipalRoot f) :=
  (uniformPrincipalRoot_selfAdjoint f hreal).ringInverse

variable [MeasurableSpace α] [BorelSpace α]

theorem compactExtensionSymbol_real (s : Set α) (hs : MeasurableSet s) (f : s →ᵇ ℂ)
    (hf : IsSelfAdjoint f) (x : α) :
    (starRingEnd ℂ) ((compactExtensionSymbol s hs f).symbol x) =
      (compactExtensionSymbol s hs f).symbol x := by
  by_cases hx : x ∈ s
  · simp only [compactExtensionSymbol, hx, ↓reduceDIte]
    exact congrArg (fun g : s →ᵇ ℂ => g ⟨x, hx⟩) hf.star_eq
  · simp only [compactExtensionSymbol, hx, ↓reduceDIte, map_zero]

theorem localizedCompactMultiplier_selfAdjoint
    (μ : Measure α) (s : Set α) (hs : MeasurableSet s)
    (b : BoundedSymbol α) (hb : ∀ x, (starRingEnd ℂ) (b.symbol x) = b.symbol x)
    (f : s →ᵇ ℂ) (hf : IsSelfAdjoint f) :
    IsSelfAdjoint (localizedCompactMultiplier μ s hs b f) := by
  change IsSelfAdjoint (b.operator μ * (compactExtensionSymbol s hs f).operator μ)
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_selfAdjoint
  intro x
  simp only [boundedSymbolMul, map_mul, hb x, compactExtensionSymbol_real s hs f hf x]

end HighDimensionalNeumannPolya
