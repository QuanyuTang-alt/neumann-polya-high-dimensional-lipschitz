module

public import HighDimensionalNeumannPolya.SourceLayerOriginalPaths
public import HighDimensionalNeumannPolya.SourceLayerFiniteSums
public import Mathlib.Data.Fin.Tuple.Basic

/-!
Exact finite reconstruction of whole original source words and their
right-projection defects. Layer assignments index only the multiplier
positions; projection positions do not create extra summation indices.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

inductive SourceWordPathFactor (ε : ℝ≥0) (t : ℝ) (d : ℕ)
  | multiplier (a : SupportedComplexSourceFactor ε t d)
  | projection

def sourceWordMultiplierCount {ε : ℝ≥0} {t : ℝ} :
    List (SourceWordPathFactor ε t d) → ℕ
  | [] => 0
  | .multiplier _ :: us => sourceWordMultiplierCount us + 1
  | .projection :: us => sourceWordMultiplierCount us

def sourceWordLayerDegree {ε : ℝ≥0} {t : ℝ} :
    List (SourceWordPathFactor ε t d) → ℕ
  | [] => 0
  | .multiplier a :: us => a.factor.degree + 1 + sourceWordLayerDegree us
  | .projection :: us => sourceWordLayerDegree us

def sourceWordLayers {ε : ℝ≥0} {t : ℝ} (K : ℕ) :
    (us : List (SourceWordPathFactor ε t d)) →
      (Fin (sourceWordMultiplierCount us) → Fin (K + 1)) →
        List (SourceLayerPathFactor ε t d)
  | [], _ => []
  | .multiplier a :: us, ns =>
      .multiplier a (ns (0 : Fin (sourceWordMultiplierCount us + 1))).val ::
        sourceWordLayers K us (Fin.tail ns)
  | .projection :: us, ns => .projection :: sourceWordLayers K us ns

def sourceOriginalWord {ε : ℝ≥0} {t : ℝ} (P : FreeL2 d →L[ℂ] FreeL2 d) :
    List (SourceWordPathFactor ε t d) → FreeL2 d →L[ℂ] FreeL2 d
  | [] => 1
  | .multiplier a :: us => a.symbol.operator volume * sourceOriginalWord P us
  | .projection :: us => P * sourceOriginalWord P us

def sourceOriginalFreeProduct {ε : ℝ≥0} {t : ℝ} :
    List (SourceWordPathFactor ε t d) → FreeL2 d →L[ℂ] FreeL2 d
  | [] => 1
  | .multiplier a :: us => a.symbol.operator volume * sourceOriginalFreeProduct us
  | .projection :: us => sourceOriginalFreeProduct us

def sourceOriginalRightDefect {ε : ℝ≥0} {t : ℝ}
    (Ω : Opens (Point d)) (us : List (SourceWordPathFactor ε t d)) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  sourceOriginalWord (positionProjection Ω) us -
    sourceOriginalFreeProduct us * positionProjection Ω

theorem exists_uniform_finite_source_layer_symbol_cutoff (ε : ℝ≥0) (t : ℝ) (d : ℕ) :
    ∃ K : ℕ, ∀ a : SupportedComplexSourceFactor ε t d,
      ∀ ξ : Point d, (∑ n : Fin (K + 1), (a.layer n.val).factor.value (physicalMomentum ξ)) =
        a.factor.value (physicalMomentum ξ) := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((d : ℝ) / 2 + t +
    80 * ε * (1 + 2 * Real.pi * frozenFrequencyRadius ε ((d : ℝ) / 2) (t + 1)))
  refine ⟨K, ?_⟩
  intro a ξ
  calc
    _ = ∑ n ∈ Finset.range (K + 1), (a.layer n).factor.value (physicalMomentum ξ) :=
      Fin.sum_univ_eq_sum_range (fun n => (a.layer n).factor.value (physicalMomentum ξ)) (K + 1)
    _ = _ := by
      change (∑ n ∈ Finset.range (K + 1),
        physicalComplexSourceLayerPiece ε t n a.factor.value (physicalMomentum ξ)) =
          a.factor.value (physicalMomentum ξ)
      rw [physicalComplexSourceLayerPiece_sum]
      by_cases hx : -1 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ
      · have hξ : ‖ξ‖ ≤ frozenFrequencyRadius ε ((d : ℝ) / 2) (t + 1) := by
          by_contra hn
          have hneg := frozenXSymbol_neg_outside ε ((d : ℝ) / 2) (t + 1) ξ (lt_of_not_ge hn)
          unfold frozenXSymbol at hx hneg
          linarith only [hx, hneg]
        have hg := regularization_le ε ξ
        have hnorm : ‖physicalMomentum ξ‖ ≤
            2 * Real.pi * frozenFrequencyRadius ε ((d : ℝ) / 2) (t + 1) := by
          rw [norm_physicalMomentum]
          exact mul_le_mul_of_nonneg_left hξ (by positivity)
        have hg' := hg.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hnorm)
          (by positivity : 0 ≤ 40 * (ε : ℝ)))
        have hz : physicalLayerCoordinate ε t (physicalMomentum ξ) ≤ K := by
          rw [physicalLayerCoordinate_physicalMomentum, frozenXSymbol]
          nlinarith only [hg', hK, sq_nonneg ‖physicalMomentum ξ‖]
        rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz)]
        simp only [sub_zero, Complex.ofReal_one, mul_one]
      · have hx' : physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum ξ) < -1 := by
          rw [physicalXSymbol_physicalMomentum]
          exact lt_of_not_ge hx
        rw [a.source _ hx', zero_mul]

theorem source_layer_operator_sum_of_symbol_sum {ε : ℝ≥0} {t : ℝ} (K : ℕ)
    (a : SupportedComplexSourceFactor ε t d)
    (hK : ∀ ξ : Point d,
      (∑ n : Fin (K + 1), (a.layer n.val).factor.value (physicalMomentum ξ)) =
        a.factor.value (physicalMomentum ξ)) :
    (∑ n : Fin (K + 1), (a.layer n.val).symbol.operator volume) = a.symbol.operator volume := by
  rw [← boundedSymbolFinsetSum_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  exact hK

theorem exists_uniform_finite_source_layer_cutoff (ε : ℝ≥0) (t : ℝ) (d : ℕ) :
    ∃ K : ℕ, ∀ a : SupportedComplexSourceFactor ε t d,
      (∑ n : Fin (K + 1), (a.layer n.val).symbol.operator volume) =
        a.symbol.operator volume := by
  obtain ⟨K, hK⟩ := exists_uniform_finite_source_layer_symbol_cutoff ε t d
  exact ⟨K, fun a => source_layer_operator_sum_of_symbol_sum K a (hK a)⟩

theorem sum_fin_function_succ {α R : Type*} [Fintype α] [AddCommMonoid R] (k : ℕ)
    (f : (Fin (k + 1) → α) → R) :
    (∑ ns, f ns) = ∑ n : α, ∑ ms : Fin k → α, f (Fin.cons n ms) := by
  calc
    _ = ∑ p : α × (Fin k → α), f (Fin.cons p.1 p.2) :=
      ((Fin.consEquiv (fun _ : Fin (k + 1) => α)).sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

theorem sourceWordLayers_length {ε : ℝ≥0} {t : ℝ} (K : ℕ)
    (us : List (SourceWordPathFactor ε t d))
    (ns : Fin (sourceWordMultiplierCount us) → Fin (K + 1)) :
    (sourceWordLayers K us ns).length = us.length := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases u with
    | multiplier a => exact congrArg Nat.succ (ih (Fin.tail ns))
    | projection => exact congrArg Nat.succ (ih ns)

theorem sourceWordLayers_degree {ε : ℝ≥0} {t : ℝ} (K : ℕ)
    (us : List (SourceWordPathFactor ε t d))
    (ns : Fin (sourceWordMultiplierCount us) → Fin (K + 1)) :
    sourceLayerPathDegree (sourceWordLayers K us ns) = sourceWordLayerDegree us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases u with
    | multiplier a => exact congrArg (fun m => a.factor.degree + 1 + m) (ih (Fin.tail ns))
    | projection => exact ih ns

theorem layerTupleMaximum_succ {k K : ℕ} (ns : Fin (k + 1) → Fin (K + 1)) :
    layerTupleMaximum ns = max (ns 0).val (layerTupleMaximum (Fin.tail ns)) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    refine Fin.cases ?_ (fun i => ?_) i
    · exact le_max_left _ _
    · exact (Finset.le_sup (f := fun i : Fin k => (ns i.succ).val)
        (Finset.mem_univ i)).trans (le_max_right _ _)
  · apply max_le
    · exact Finset.le_sup (f := fun i : Fin (k + 1) => (ns i).val) (Finset.mem_univ 0)
    · apply Finset.sup_le
      intro i _
      exact Finset.le_sup (f := fun i : Fin (k + 1) => (ns i).val) (Finset.mem_univ i.succ)

theorem sourceWordLayers_maximum {ε : ℝ≥0} {t : ℝ} (K : ℕ)
    (us : List (SourceWordPathFactor ε t d))
    (ns : Fin (sourceWordMultiplierCount us) → Fin (K + 1)) :
    sourceLayerPathMaximum (sourceWordLayers K us ns) = layerTupleMaximum ns := by
  induction us with
  | nil =>
    change Fin 0 → Fin (K + 1) at ns
    change 0 = layerTupleMaximum ns
    simp [layerTupleMaximum]
  | cons u us ih =>
    cases u with
    | projection => exact ih ns
    | multiplier a =>
      change Fin (sourceWordMultiplierCount us + 1) → Fin (K + 1) at ns
      change max (ns (0 : Fin (sourceWordMultiplierCount us + 1))).val
        (sourceLayerPathMaximum (sourceWordLayers K us (Fin.tail ns))) = _
      rw [ih]
      exact (layerTupleMaximum_succ (k := sourceWordMultiplierCount us) ns).symm

theorem sourceWordLayers_multiplier_base_mem {ε : ℝ≥0} {t : ℝ} (K : ℕ)
    (us : List (SourceWordPathFactor ε t d))
    (ns : Fin (sourceWordMultiplierCount us) → Fin (K + 1))
    {a : SupportedComplexSourceFactor ε t d} {n : ℕ}
    (ha : SourceLayerPathFactor.multiplier a n ∈ sourceWordLayers K us ns) :
    SourceWordPathFactor.multiplier a ∈ us := by
  induction us with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons u us ih =>
    cases u with
    | projection =>
      apply List.mem_cons_of_mem
      apply ih ns
      rcases List.mem_cons.mp ha with he | ht
      · cases he
      · exact ht
    | multiplier b =>
      rcases List.mem_cons.mp ha with he | ht
      · cases he
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (Fin.tail ns) ht)

theorem sourceWordLayers_member_layer {ε : ℝ≥0} {t : ℝ} (K : ℕ)
    (us : List (SourceWordPathFactor ε t d))
    (ns : Fin (sourceWordMultiplierCount us) → Fin (K + 1))
    {a : SupportedComplexSourceFactor ε t d}
    (ha : SourceWordPathFactor.multiplier a ∈ us) :
    ∃ n, SourceLayerPathFactor.multiplier a n ∈ sourceWordLayers K us ns := by
  induction us with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons u us ih =>
    cases u with
    | projection =>
      have ht : SourceWordPathFactor.multiplier a ∈ us := by
        rcases List.mem_cons.mp ha with he | ht
        · cases he
        · exact ht
      obtain ⟨n, hn⟩ := ih ns ht
      exact ⟨n, List.mem_cons_of_mem _ hn⟩
    | multiplier b =>
      rcases List.mem_cons.mp ha with he | ht
      · cases he
        exact ⟨(ns (0 : Fin (sourceWordMultiplierCount us + 1))).val, List.mem_cons_self⟩
      · obtain ⟨n, hn⟩ := ih (Fin.tail ns) ht
        exact ⟨n, List.mem_cons_of_mem _ hn⟩

theorem sourceWordLayers_projection_mem {ε : ℝ≥0} {t : ℝ} (K : ℕ)
    (us : List (SourceWordPathFactor ε t d))
    (ns : Fin (sourceWordMultiplierCount us) → Fin (K + 1))
    (hp : SourceWordPathFactor.projection ∈ us) :
    SourceLayerPathFactor.projection ∈ sourceWordLayers K us ns := by
  induction us with
  | nil => exact False.elim (List.not_mem_nil hp)
  | cons u us ih =>
    cases u with
    | projection => exact List.mem_cons_self
    | multiplier a =>
      apply List.mem_cons_of_mem
      apply ih (Fin.tail ns)
      rcases List.mem_cons.mp hp with he | ht
      · cases he
      · exact ht

theorem sourceWordLayers_word_sum {ε : ℝ≥0} {t : ℝ} (K : ℕ)
    (hK : ∀ a : SupportedComplexSourceFactor ε t d,
      (∑ n : Fin (K + 1), (a.layer n.val).symbol.operator volume) = a.symbol.operator volume)
    (P : FreeL2 d →L[ℂ] FreeL2 d) (us : List (SourceWordPathFactor ε t d)) :
    (∑ ns : Fin (sourceWordMultiplierCount us) → Fin (K + 1),
      sourceLayerWord P (sourceWordLayers K us ns)) = sourceOriginalWord P us := by
  induction us with
  | nil =>
    change (∑ _ns : Fin 0 → Fin (K + 1), (1 : FreeL2 d →L[ℂ] FreeL2 d)) = 1
    simp
  | cons u us ih =>
    cases u with
    | projection =>
      change (∑ ns, P * sourceLayerWord P (sourceWordLayers K us ns)) = _
      rw [← Finset.mul_sum, ih]
      rfl
    | multiplier a =>
      change (∑ ns : Fin (sourceWordMultiplierCount us + 1) → Fin (K + 1),
        sourceLayerWord P (sourceWordLayers K (.multiplier a :: us) ns)) = _
      rw [sum_fin_function_succ]
      simp only [sourceWordLayers, Fin.cons_zero, Fin.tail_cons, sourceLayerWord]
      simp_rw [← Finset.mul_sum, ih]
      rw [← Finset.sum_mul, hK]
      rfl

theorem sourceWordLayers_freeProduct_sum {ε : ℝ≥0} {t : ℝ} (K : ℕ)
    (hK : ∀ a : SupportedComplexSourceFactor ε t d,
      (∑ n : Fin (K + 1), (a.layer n.val).symbol.operator volume) = a.symbol.operator volume)
    (us : List (SourceWordPathFactor ε t d)) :
    (∑ ns : Fin (sourceWordMultiplierCount us) → Fin (K + 1),
      sourceLayerFreeProduct (sourceWordLayers K us ns)) = sourceOriginalFreeProduct us := by
  induction us with
  | nil =>
    change (∑ _ns : Fin 0 → Fin (K + 1), (1 : FreeL2 d →L[ℂ] FreeL2 d)) = 1
    simp
  | cons u us ih =>
    cases u with
    | projection => exact ih
    | multiplier a =>
      change (∑ ns : Fin (sourceWordMultiplierCount us + 1) → Fin (K + 1),
        sourceLayerFreeProduct (sourceWordLayers K (.multiplier a :: us) ns)) = _
      rw [sum_fin_function_succ]
      simp only [sourceWordLayers, Fin.cons_zero, Fin.tail_cons, sourceLayerFreeProduct]
      simp_rw [← Finset.mul_sum, ih]
      rw [← Finset.sum_mul, hK]
      rfl

theorem sourceWordLayers_defect_sum {ε : ℝ≥0} {t : ℝ} (K : ℕ)
    (hK : ∀ a : SupportedComplexSourceFactor ε t d,
      (∑ n : Fin (K + 1), (a.layer n.val).symbol.operator volume) = a.symbol.operator volume)
    (Ω : Opens (Point d)) (us : List (SourceWordPathFactor ε t d)) :
    (∑ ns : Fin (sourceWordMultiplierCount us) → Fin (K + 1),
      sourceLayerRightDefect Ω (sourceWordLayers K us ns)) =
        sourceOriginalRightDefect Ω us := by
  unfold sourceLayerRightDefect sourceOriginalRightDefect
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sourceWordLayers_word_sum K hK,
    sourceWordLayers_freeProduct_sum K hK]

end HighDimensionalNeumannPolya
