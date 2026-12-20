module

public import HighDimensionalNeumannPolya.KernelPathExpansion
public import HighDimensionalNeumannPolya.RetainedPowerProducts
public import HighDimensionalNeumannPolya.RetainedFrozenRadialWords

/-!
The four paths of the actual retained numerator. Their ordered Cartesian
expansion retains all roots, inverse denominators, cutoffs and kernel kinds.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def retainedRootPowers : PositiveRetainedPowers :=
  ⟨⟨fixedLowXRootPowers, 1⟩, by norm_num⟩

def retainedXRootPowers : PositiveRetainedPowers :=
  ⟨⟨fixedLowXXRootPowers, 1⟩, by norm_num⟩

def retainedSquarePowers : PositiveRetainedPowers :=
  ⟨⟨fixedLowXSquarePowers, 1⟩, by norm_num⟩

inductive NumeratorPathKind
  | left
  | right
  | quadratic
  | damped
  deriving DecidableEq

def NumeratorPathKind.path : NumeratorPathKind →
    KernelPath PositiveRetainedPowers RadialKernelKind
  | .left => ⟨[(retainedXRootPowers, .position)], retainedRootPowers⟩
  | .right => ⟨[(retainedRootPowers, .position)], retainedXRootPowers⟩
  | .quadratic => ⟨[(retainedRootPowers, .position),
      (retainedSquarePowers, .position)], retainedRootPowers⟩
  | .damped => ⟨[(retainedRootPowers, .damped)], retainedRootPowers⟩

def NumeratorPathKind.sign : NumeratorPathKind → ℂ
  | .quadratic => -1
  | _ => 1

def numeratorPathKinds : List NumeratorPathKind := [.left, .right, .quadratic, .damped]

theorem NumeratorPathKind.path_length_pos (s : NumeratorPathKind) :
    1 ≤ s.path.letters.length := by
  cases s <;> norm_num [NumeratorPathKind.path]

def numeratorChoicePath : List NumeratorPathKind →
    KernelPath PositiveRetainedPowers RadialKernelKind
  | [] => NumeratorPathKind.left.path
  | s :: ss => s.path.collapse PositiveRetainedPowers.combine (ss.map NumeratorPathKind.path)

def numeratorChoiceCoefficient (ss : List NumeratorPathKind) : ℂ :=
  (ss.map NumeratorPathKind.sign).prod

def numeratorChoiceLetters (ss : List NumeratorPathKind) : List RetainedRadialCoefficient :=
  ((numeratorChoicePath ss).close PositiveRetainedPowers.combine).map
    (fun x => ⟨x.1.powers, x.1.positiveCutoff, x.2⟩)

theorem numeratorChoicePath_length_ge (ss : List NumeratorPathKind) (hs : ss ≠ []) :
    ss.length ≤ (numeratorChoicePath ss).letters.length := by
  cases ss with
  | nil => exact (hs rfl).elim
  | cons s ss =>
    have h := KernelPath.collapse_length_ge PositiveRetainedPowers.combine s.path
      (ss.map NumeratorPathKind.path) s.path_length_pos (by
        intro p hp
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
        exact q.path_length_pos)
    simpa only [numeratorChoicePath, List.length_cons, List.length_map, Nat.add_comm] using h

theorem numeratorChoiceLetters_length_ge (ss : List NumeratorPathKind) (hs : ss ≠ []) :
    ss.length ≤ (numeratorChoiceLetters ss).length := by
  rw [numeratorChoiceLetters, List.length_map, KernelPath.close_length]
  exact numeratorChoicePath_length_ge ss hs

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A]

def numeratorPathSum (m : PositiveRetainedPowers → A)
    (k : RadialKernelKind → A) : A :=
  (numeratorPathKinds.map (fun s => s.sign • s.path.value m k)).sum

theorem numeratorPathSum_eq (m : PositiveRetainedPowers → A)
    (k : RadialKernelKind → A) :
    numeratorPathSum m k =
      m retainedXRootPowers * k .position * m retainedRootPowers +
        m retainedRootPowers * k .position * m retainedXRootPowers -
        m retainedRootPowers * k .position * m retainedSquarePowers *
          k .position * m retainedRootPowers +
        m retainedRootPowers * k .damped * m retainedRootPowers := by
  simp only [numeratorPathSum, numeratorPathKinds, NumeratorPathKind.path,
    NumeratorPathKind.sign, KernelPath.value, kernelWord, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil,
    mul_one, one_smul, neg_smul, add_zero]
  simp only [mul_assoc, sub_eq_add_neg]
  abel

theorem numeratorChoice_value (m : PositiveRetainedPowers → A)
    (k : RadialKernelKind → A)
    (hm : ∀ a b, m (a.combine b) = m a * m b)
    (ss : List NumeratorPathKind) (hs : ss ≠ []) :
    (ss.map (fun s => s.sign • s.path.value m k)).prod =
      numeratorChoiceCoefficient ss • (numeratorChoicePath ss).value m k := by
  have hprod (ss : List NumeratorPathKind) :
      (ss.map (fun s => s.sign • s.path.value m k)).prod =
        (ss.map NumeratorPathKind.sign).prod • (ss.map (fun s => s.path.value m k)).prod := by
    induction ss with
    | nil => exact (one_smul ℂ _).symm
    | cons s ss ih =>
      simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]
  rw [hprod]
  cases ss with
  | nil => exact (hs rfl).elim
  | cons s ss =>
    rw [numeratorChoicePath, KernelPath.value_collapse _ _ _ hm]
    simp only [numeratorChoiceCoefficient, List.map_cons, List.prod_cons,
      List.map_map, Function.comp_def]

def numeratorPowerChoices (n : ℕ) : List (List NumeratorPathKind) :=
  separatedCoefficientChoices (List.replicate n numeratorPathKinds)

theorem numeratorPowerChoices_length (n : ℕ) (ss : List NumeratorPathKind)
    (hss : ss ∈ numeratorPowerChoices n) : ss.length = n := by
  have h := separatedCoefficientChoices_length (List.replicate n numeratorPathKinds) ss hss
  simpa only [List.length_replicate] using h

theorem numeratorPathSum_pow (m : PositiveRetainedPowers → A)
    (k : RadialKernelKind → A)
    (hm : ∀ a b, m (a.combine b) = m a * m b) (n : ℕ) (hn : 0 < n) :
    numeratorPathSum m k ^ n =
      ((numeratorPowerChoices n).map (fun ss =>
        numeratorChoiceCoefficient ss • (numeratorChoicePath ss).value m k)).sum := by
  have h := separatedCoefficientChoices_prod_sum (List.replicate n numeratorPathKinds)
    (fun s => s.sign • s.path.value m k)
  simp only [List.map_replicate, List.prod_replicate] at h
  change (numeratorPathKinds.map (fun s => s.sign • s.path.value m k)).sum ^ n = _
  rw [← h]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ss hss
  have hlen := numeratorPowerChoices_length n ss hss
  apply numeratorChoice_value m k hm ss
  intro he
  rw [he, List.length_nil] at hlen
  omega

end Algebra

variable {d : ℕ}

theorem fixedLowXDampedNumerator_eq_pathSum (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (τ : ℝ≥0) (hτ : 0 < τ) :
    fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ =
      numeratorPathSum
        (fun s => (s.physicalSymbol ε ha (hδ.trans_le hδt) hl r hr R).operator volume)
        (fun k => k.operator Ω τ hτ) := by
  rw [numeratorPathSum_eq]
  simp only [PositiveRetainedPowers.physicalSymbol, retainedRootPowers,
    retainedXRootPowers, retainedSquarePowers,
    physicalRetainedPowerSymbol_oneCutoff ε ha hδ hδt hl hR r hr,
    RadialKernelKind.operator, fixedLowXDampedNumerator, fixedProductLowXDampedOperator,
    threeWeightNumerator]

theorem rawRetainedNumerator_eq_pathSum (Ω : Opens (Point d)) {a : ℝ}
    (ha : 0 < a) (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) :
    rawRetainedNumerator Ω ha R τ hτ =
      numeratorPathSum
        (fun s => ((s.radialProfile ha R).symbol 0).operator volume)
        (fun k => k.operator Ω τ hτ) := by
  rw [numeratorPathSum_eq]
  rfl

theorem fixedLowXDampedNumerator_pow_paths (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (n : ℕ) (hn : 0 < n) :
    fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ ^ n =
      ((numeratorPowerChoices n).map (fun ss => numeratorChoiceCoefficient ss •
        (numeratorChoicePath ss).value
          (fun s => (s.physicalSymbol ε ha (hδ.trans_le hδt) hl r hr R).operator volume)
          (fun k => k.operator Ω τ hτ))).sum := by
  rw [fixedLowXDampedNumerator_eq_pathSum Ω ε ha hδ hδt hl hR r hr τ hτ]
  exact numeratorPathSum_pow _ _ (fun s v =>
    physicalRetainedPowerSymbol_operator_mul ε ha (hδ.trans_le hδt) hl r hr R
      s.powers v.powers) n hn

theorem rawRetainedNumerator_pow_paths (Ω : Opens (Point d)) {a : ℝ}
    (ha : 0 < a) (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (n : ℕ) (hn : 0 < n) :
    rawRetainedNumerator Ω ha R τ hτ ^ n =
      ((numeratorPowerChoices n).map (fun ss => numeratorChoiceCoefficient ss •
        (numeratorChoicePath ss).value
          (fun s => ((s.radialProfile ha R).symbol 0).operator volume)
          (fun k => k.operator Ω τ hτ))).sum := by
  rw [rawRetainedNumerator_eq_pathSum Ω ha R τ hτ]
  exact numeratorPathSum_pow _ _ (fun s v => s.radialOperator_mul v ha R 0) n hn

end HighDimensionalNeumannPolya
