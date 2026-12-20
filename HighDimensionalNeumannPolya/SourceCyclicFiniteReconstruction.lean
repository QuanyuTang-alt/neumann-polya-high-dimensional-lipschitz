module

public import HighDimensionalNeumannPolya.SourceLayerPairSelection
public import HighDimensionalNeumannPolya.SourceWordFiniteReconstruction
public import HighDimensionalNeumannPolya.BudgetedSourceWords
public import HighDimensionalNeumannPolya.FiniteTraceSums

/-!
Complete finite layer reconstruction of cyclic source operators,
their scalar product integrals and their actual trace errors.
Integrability follows from the source support of a nonempty word.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourceCyclicLayers {ε : ℝ≥0} {t : ℝ} (K : ℕ) :
    (as : List (SupportedComplexSourceFactor ε t d)) →
      (Fin as.length → Fin (K + 1)) → List (SupportedComplexSourceFactor ε t d × ℕ)
  | [], _ => []
  | a :: as, ns =>
      (a, (ns (0 : Fin (as.length + 1))).val) :: sourceCyclicLayers K as (Fin.tail ns)

def sourceCyclicLayerDegree {ε : ℝ≥0} {t : ℝ} :
    List (SupportedComplexSourceFactor ε t d) → ℕ
  | [] => 0
  | a :: as => a.factor.degree + 1 + sourceCyclicLayerDegree as

def sourceScalarWord {ε : ℝ≥0} {t : ℝ}
    (as : List (SupportedComplexSourceFactor ε t d)) (ξ : Point d) : ℂ :=
  complexSourceWordValue (as.map SupportedComplexSourceFactor.factor) (physicalMomentum ξ)

theorem sourceCyclicLayers_length {ε : ℝ≥0} {t : ℝ} (K : ℕ)
    (as : List (SupportedComplexSourceFactor ε t d)) (ns : Fin as.length → Fin (K + 1)) :
    (sourceCyclicLayers K as ns).length = as.length := by
  induction as with
  | nil => rfl
  | cons a as ih => exact congrArg Nat.succ (ih (Fin.tail ns))

theorem sourceCyclicLayers_degree {ε : ℝ≥0} {t : ℝ} (K : ℕ)
    (as : List (SupportedComplexSourceFactor ε t d)) (ns : Fin as.length → Fin (K + 1)) :
    sourceLayerPairDegree (sourceCyclicLayers K as ns) = sourceCyclicLayerDegree as := by
  induction as with
  | nil => rfl
  | cons a as ih => exact congrArg (fun m => a.factor.degree + 1 + m) (ih (Fin.tail ns))

theorem sourceCyclicLayers_maximum {ε : ℝ≥0} {t : ℝ} (K : ℕ)
    (as : List (SupportedComplexSourceFactor ε t d)) (ns : Fin as.length → Fin (K + 1)) :
    sourceLayerPairMaximum (sourceCyclicLayers K as ns) = layerTupleMaximum ns := by
  induction as with
  | nil => simp [sourceCyclicLayers, sourceLayerPairMaximum, sourceLayerPairPath,
      sourceLayerPathMaximum, layerTupleMaximum]
  | cons a as ih =>
    change max (ns (0 : Fin (as.length + 1))).val
      (sourceLayerPairMaximum (sourceCyclicLayers K as (Fin.tail ns))) = layerTupleMaximum ns
    rw [ih]
    exact (layerTupleMaximum_succ ns).symm

theorem sourceCyclicLayers_base_mem {ε : ℝ≥0} {t : ℝ} (K : ℕ)
    (as : List (SupportedComplexSourceFactor ε t d)) (ns : Fin as.length → Fin (K + 1))
    {u : SupportedComplexSourceFactor ε t d × ℕ} (hu : u ∈ sourceCyclicLayers K as ns) :
    u.1 ∈ as := by
  induction as with
  | nil => exact False.elim (List.not_mem_nil hu)
  | cons a as ih =>
    rcases List.mem_cons.mp hu with he | ht
    · cases he
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (Fin.tail ns) ht)

theorem sourceCyclicLayers_member_layer {ε : ℝ≥0} {t : ℝ} (K : ℕ)
    (as : List (SupportedComplexSourceFactor ε t d)) (ns : Fin as.length → Fin (K + 1))
    {a : SupportedComplexSourceFactor ε t d} (ha : a ∈ as) :
    ∃ n, (a, n) ∈ sourceCyclicLayers K as ns := by
  induction as with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons b as ih =>
    rcases List.mem_cons.mp ha with he | ht
    · cases he
      exact ⟨(ns (0 : Fin (as.length + 1))).val, List.mem_cons_self⟩
    · obtain ⟨n, hn⟩ := ih (Fin.tail ns) ht
      exact ⟨n, List.mem_cons_of_mem _ hn⟩

theorem sourceCyclicLayers_scalar_sum {ε : ℝ≥0} {t : ℝ} (K : ℕ)
    (hK : ∀ a : SupportedComplexSourceFactor ε t d, ∀ ξ : Point d,
      (∑ n : Fin (K + 1), (a.layer n.val).factor.value (physicalMomentum ξ)) =
        a.factor.value (physicalMomentum ξ))
    (as : List (SupportedComplexSourceFactor ε t d)) (ξ : Point d) :
    (∑ ns : Fin as.length → Fin (K + 1),
      sourceScalarWord (sourceLayerPairSources (sourceCyclicLayers K as ns)) ξ) =
        sourceScalarWord as ξ := by
  induction as with
  | nil =>
    change (∑ _ns : Fin 0 → Fin (K + 1), (1 : ℂ)) = 1
    simp
  | cons a as ih =>
    change (∑ ns : Fin (as.length + 1) → Fin (K + 1),
      sourceScalarWord (sourceLayerPairSources (sourceCyclicLayers K (a :: as) ns)) ξ) =
        sourceScalarWord (a :: as) ξ
    rw [sum_fin_function_succ]
    change (∑ n : Fin (K + 1), ∑ ms : Fin as.length → Fin (K + 1),
      (a.layer n.val).factor.value (physicalMomentum ξ) *
        sourceScalarWord (sourceLayerPairSources (sourceCyclicLayers K as ms)) ξ) = _
    simp_rw [← Finset.mul_sum, ih]
    rw [← Finset.sum_mul, hK]
    rfl

theorem sourceCyclicLayers_operator_sum {ε : ℝ≥0} {t : ℝ} (K : ℕ)
    (hK : ∀ a : SupportedComplexSourceFactor ε t d,
      (∑ n : Fin (K + 1), (a.layer n.val).symbol.operator volume) = a.symbol.operator volume)
    (Ω : Opens (Point d)) (as : List (SupportedComplexSourceFactor ε t d)) :
    (∑ ns : Fin as.length → Fin (K + 1),
      sourceProjectionWord Ω (sourceLayerPairSources (sourceCyclicLayers K as ns))) =
        sourceProjectionWord Ω as := by
  induction as with
  | nil =>
    change (∑ _ns : Fin 0 → Fin (K + 1), positionProjection Ω) = positionProjection Ω
    simp
  | cons a as ih =>
    change (∑ ns : Fin (as.length + 1) → Fin (K + 1),
      sourceProjectionWord Ω (sourceLayerPairSources (sourceCyclicLayers K (a :: as) ns))) =
        sourceProjectionWord Ω (a :: as)
    rw [sum_fin_function_succ]
    change (∑ n : Fin (K + 1), ∑ ms : Fin as.length → Fin (K + 1),
      positionProjection Ω * (a.layer n.val).symbol.operator volume *
        sourceProjectionWord Ω (sourceLayerPairSources (sourceCyclicLayers K as ms))) = _
    simp_rw [← Finset.mul_sum, ih]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hK]
    rfl

theorem sourceScalarWord_integrable {ε : ℝ≥0} {t : ℝ}
    (as : List (SupportedComplexSourceFactor ε t d)) (hne : as ≠ []) :
    Integrable (sourceScalarWord as) := by
  cases as with
  | nil => exact False.elim (hne rfl)
  | cons a as =>
    have hs : ComplexPhysicalSourceSupported ε t
        (complexSourceWordValue ((a :: as).map SupportedComplexSourceFactor.factor)) :=
      complexSourceWordValue_sourceSupported
        (List.mem_map.mpr ⟨a, List.mem_cons_self, rfl⟩) a.source
    let m := complexSourceBoundedSymbol
      (contDiff_complexSourceWordValue ((a :: as).map SupportedComplexSourceFactor.factor)) hs
    let R : ℝ≥0 := frozenFrequencyRadius ε ((d : ℝ) / 2) (t + 1)
    apply boundedSymbol_integrable_of_compact_support m R
    intro ξ hξ
    apply hs (physicalMomentum ξ)
    rw [physicalXSymbol_physicalMomentum]
    have h := frozenXSymbol_neg_outside ε ((d : ℝ) / 2) (t + 1) ξ
      (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ)
    unfold frozenXSymbol at h ⊢
    linarith only [h]

theorem sourceCyclicLayers_sources_ne_nil {ε : ℝ≥0} {t : ℝ} (K : ℕ)
    (as : List (SupportedComplexSourceFactor ε t d)) (hne : as ≠ [])
    (ns : Fin as.length → Fin (K + 1)) :
    sourceLayerPairSources (sourceCyclicLayers K as ns) ≠ [] := by
  intro h
  have hl := congrArg List.length h
  rw [sourceLayerPairSources, List.length_map, sourceCyclicLayers_length, List.length_nil] at hl
  exact hne (List.length_eq_zero_iff.mp hl)

theorem sourceCyclicLayers_integral_sum {ε : ℝ≥0} {t : ℝ} (K : ℕ)
    (hK : ∀ a : SupportedComplexSourceFactor ε t d, ∀ ξ : Point d,
      (∑ n : Fin (K + 1), (a.layer n.val).factor.value (physicalMomentum ξ)) =
        a.factor.value (physicalMomentum ξ))
    (as : List (SupportedComplexSourceFactor ε t d)) (hne : as ≠ []) :
    (∑ ns : Fin as.length → Fin (K + 1),
      ∫ ξ, sourceScalarWord (sourceLayerPairSources (sourceCyclicLayers K as ns)) ξ) =
        ∫ ξ, sourceScalarWord as ξ := by
  rw [← integral_finsetSum _ (fun ns _ => sourceScalarWord_integrable _
    (sourceCyclicLayers_sources_ne_nil K as hne ns))]
  simp_rw [sourceCyclicLayers_scalar_sum K hK]

theorem sourceCyclicLayers_trace_error_sum {ε : ℝ≥0} {t : ℝ} (K : ℕ)
    (hK : ∀ a : SupportedComplexSourceFactor ε t d, ∀ ξ : Point d,
      (∑ n : Fin (K + 1), (a.layer n.val).factor.value (physicalMomentum ξ)) =
        a.factor.value (physicalMomentum ξ))
    (Ω : Opens (Point d)) (as : List (SupportedComplexSourceFactor ε t d)) (hne : as ≠ [])
    (hc : ∀ ns : Fin as.length → Fin (K + 1),
      IsTraceClass (sourceProjectionWord Ω (sourceLayerPairSources (sourceCyclicLayers K as ns)))) :
    IsTraceClass (sourceProjectionWord Ω as) ∧
      (∑ ns : Fin as.length → Fin (K + 1),
        sourceCyclicTraceError Ω (sourceLayerPairSources (sourceCyclicLayers K as ns))) =
          sourceCyclicTraceError Ω as := by
  have hop := sourceCyclicLayers_operator_sum K
    (fun a => source_layer_operator_sum_of_symbol_sum K a (hK a)) Ω as
  have ht := operatorTrace_fintype_sum _ hc
  rw [hop] at ht
  refine ⟨ht.1, ?_⟩
  unfold sourceCyclicTraceError
  change (∑ ns : Fin as.length → Fin (K + 1),
    (operatorTrace (sourceProjectionWord Ω (sourceLayerPairSources (sourceCyclicLayers K as ns))) -
      (domainVolume (Ω : Set (Point d)) : ℂ) *
        ∫ ξ, sourceScalarWord (sourceLayerPairSources (sourceCyclicLayers K as ns)) ξ)) =
          operatorTrace (sourceProjectionWord Ω as) -
            (domainVolume (Ω : Set (Point d)) : ℂ) * ∫ ξ, sourceScalarWord as ξ
  rw [Finset.sum_sub_distrib, ← ht.2, ← Finset.mul_sum, sourceCyclicLayers_integral_sum K hK as hne]

end HighDimensionalNeumannPolya
