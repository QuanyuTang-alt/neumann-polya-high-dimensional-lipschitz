module

public import HighDimensionalNeumannPolya.OriginalPolynomialRelativePaths
public import HighDimensionalNeumannPolya.FiniteRetainedGWordMixing

/-!
Exact conservation of additive coefficient weights under path multiplication
and cyclic closure. Each numerator factor contributes denominator degree two.
The angular cutoff is retained once per closed coefficient, so its power is
the actual closed word length, including both kernels of a quadratic factor.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

section Weights

variable {α κ W : Type*} [AddCommMonoid W]

def KernelPath.weight (w : α → W) (p : KernelPath α κ) : W :=
  (p.letters.map (fun x => w x.1)).sum + w p.endpoint

theorem KernelPath.weight_multiply (merge : α → α → α) (w : α → W)
    (hw : ∀ a b, w (merge a b) = w a + w b) (p q : KernelPath α κ) :
    (p.multiply merge q).weight w = p.weight w + q.weight w := by
  cases hq : q.letters with
  | nil =>
    simp only [KernelPath.weight, KernelPath.multiply, hq, List.map_nil,
      List.sum_nil, zero_add, hw, add_assoc]
  | cons x xs =>
    rcases x with ⟨a, k⟩
    simp only [KernelPath.weight, KernelPath.multiply, hq, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons, hw]
    ac_rfl

theorem KernelPath.weight_collapse (merge : α → α → α) (w : α → W)
    (hw : ∀ a b, w (merge a b) = w a + w b)
    (p : KernelPath α κ) (ps : List (KernelPath α κ)) :
    (p.collapse merge ps).weight w = p.weight w + (ps.map (fun q => q.weight w)).sum := by
  induction ps generalizing p with
  | nil => exact (add_zero _).symm
  | cons q ps ih =>
    change ((p.multiply merge q).collapse merge ps).weight w = _
    rw [ih, KernelPath.weight_multiply merge w hw]
    simp only [List.map_cons, List.sum_cons, add_assoc]

theorem KernelPath.weight_close (merge : α → α → α) (w : α → W)
    (hw : ∀ a b, w (merge a b) = w a + w b) (p : KernelPath α κ)
    (hp : p.letters ≠ []) :
    ((p.close merge).map (fun x => w x.1)).sum = p.weight w := by
  cases he : p.letters with
  | nil => exact (hp he).elim
  | cons x xs =>
    rcases x with ⟨a, k⟩
    simp only [KernelPath.close, KernelPath.weight, he, List.map_cons, List.sum_cons, hw]
    ac_rfl

end Weights

def retainedDenominatorDegree (s : PositiveRetainedPowers) : ℕ := s.powers.powers.j

theorem retainedDenominatorDegree_combine (s w : PositiveRetainedPowers) :
    retainedDenominatorDegree (s.combine w) =
      retainedDenominatorDegree s + retainedDenominatorDegree w := rfl

theorem NumeratorPathKind.path_denominatorDegree (s : NumeratorPathKind) :
    s.path.weight retainedDenominatorDegree = 2 := by
  cases s <;> norm_num [NumeratorPathKind.path, KernelPath.weight,
    retainedDenominatorDegree, retainedRootPowers, retainedXRootPowers,
    retainedSquarePowers, fixedLowXRootPowers, fixedLowXXRootPowers, fixedLowXSquarePowers]

theorem numeratorChoicePath_denominatorDegree (ss : List NumeratorPathKind) (hs : ss ≠ []) :
    (numeratorChoicePath ss).weight retainedDenominatorDegree = 2 * ss.length := by
  cases ss with
  | nil => exact (hs rfl).elim
  | cons s ss =>
    have hc : (ss.map (fun _ => 2)).sum = 2 * ss.length := by
      induction ss with
      | nil => rfl
      | cons u us ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [ih (List.cons_ne_nil _ _)]
        omega
    rw [numeratorChoicePath, KernelPath.weight_collapse _ _ retainedDenominatorDegree_combine]
    simp only [List.map_map, Function.comp_def, NumeratorPathKind.path_denominatorDegree,
      hc, List.length_cons]
    omega

theorem numeratorChoiceLetters_denominatorDegree (ss : List NumeratorPathKind) (hs : ss ≠ []) :
    ((numeratorChoiceLetters ss).map (fun s => s.powers.powers.j)).sum = 2 * ss.length := by
  have hp : (numeratorChoicePath ss).letters ≠ [] := by
    intro h
    have hlen := numeratorChoicePath_length_ge ss hs
    rw [h, List.length_nil] at hlen
    exact hs (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen))
  simp only [numeratorChoiceLetters, List.map_map, Function.comp_def]
  change (((numeratorChoicePath ss).close PositiveRetainedPowers.combine).map
    (fun x => retainedDenominatorDegree x.1)).sum = 2 * ss.length
  rw [KernelPath.weight_close _ _ retainedDenominatorDegree_combine _ hp]
  exact numeratorChoicePath_denominatorDegree ss hs

theorem numeratorPowerChoices_denominatorDegree (n : ℕ) (hn : 0 < n)
    (ss : List NumeratorPathKind) (hss : ss ∈ numeratorPowerChoices n) :
    ((numeratorChoiceLetters ss).map (fun s => s.powers.powers.j)).sum = 2 * n := by
  have hlen := numeratorPowerChoices_length n ss hss
  have hs : ss ≠ [] := by intro h; rw [h, List.length_nil] at hlen; omega
  rw [numeratorChoiceLetters_denominatorDegree ss hs, hlen]

variable {d : ℕ}

theorem retainedGWordCoefficient_eq_cutoff_pow (ε : ℝ≥0) (t G : ℝ) (r y : Point d)
    (xs : List RetainedRadialCoefficient) :
    retainedGWordCoefficient ε t G r y xs =
      (retainedGBump G (physicalRegularization ε y) : ℂ) ^ xs.length *
        ((gaussianFrozenDenominator ε t r y)⁻¹ : ℂ) ^
          (xs.map (fun s => s.powers.powers.j)).sum := by
  induction xs with
  | nil => simp only [retainedGWordCoefficient, List.map_nil, List.prod_nil,
      List.length_nil, List.sum_nil, pow_zero, mul_one]
  | cons x xs ih =>
    change (frozenRetainedRadialCoefficient ε t G r y x.powers : ℂ) *
      retainedGWordCoefficient ε t G r y xs = _
    rw [ih]
    simp only [frozenRetainedRadialCoefficient, inversePowerProfile,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, List.length_cons, List.map_cons,
      List.sum_cons, pow_add, pow_succ]
    ring

theorem numeratorPowerChoices_GWordCoefficient (ε : ℝ≥0) (t G : ℝ) (r y : Point d)
    (n : ℕ) (hn : 0 < n) (ss : List NumeratorPathKind)
    (hss : ss ∈ numeratorPowerChoices n) :
    retainedGWordCoefficient ε t G r y (numeratorChoiceLetters ss) =
      (retainedGBump G (physicalRegularization ε y) : ℂ) ^
          (numeratorChoiceLetters ss).length *
        ((gaussianFrozenDenominator ε t r y)⁻¹ : ℂ) ^ (2 * n) := by
  rw [retainedGWordCoefficient_eq_cutoff_pow, numeratorPowerChoices_denominatorDegree n hn ss hss]

theorem originalPolynomialPowerCoefficient_mul_inverse (q : ℝ[X]) (κ D : ℝ) (n : ℕ) :
    originalPolynomialPowerCoefficient q κ n * (D⁻¹ : ℂ) ^ (2 * n) =
      originalPolynomialPowerCoefficient q (κ * D) n := by
  simp only [originalPolynomialPowerCoefficient, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_inv, mul_pow, mul_inv, pow_mul, inv_pow]
  ring

end HighDimensionalNeumannPolya
