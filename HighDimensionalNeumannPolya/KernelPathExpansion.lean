module

public import HighDimensionalNeumannPolya.FiniteSeparatedChoices
public import HighDimensionalNeumannPolya.FiniteTraceSums
public import HighDimensionalNeumannPolya.ScalarSourceTrace

/-!
Exact ordered multiplication and cyclic closure of kernel paths.
The final multiplier is merged into the next initial multiplier.
No kernel is removed, and no trace identity is used as an operator identity.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {α κ A : Type*}

structure KernelPath (α κ : Type*) where
  letters : List (α × κ)
  endpoint : α

def kernelWord [Monoid A] (m : α → A) (k : κ → A) (xs : List (α × κ)) : A :=
  (xs.map (fun x => m x.1 * k x.2)).prod

def KernelPath.value [Monoid A] (p : KernelPath α κ) (m : α → A) (k : κ → A) : A :=
  kernelWord m k p.letters * m p.endpoint

def KernelPath.multiply (merge : α → α → α) (p q : KernelPath α κ) : KernelPath α κ :=
  match q.letters with
  | [] => ⟨p.letters, merge p.endpoint q.endpoint⟩
  | (a, k) :: xs => ⟨p.letters ++ (merge p.endpoint a, k) :: xs, q.endpoint⟩

def KernelPath.close (merge : α → α → α) (p : KernelPath α κ) : List (α × κ) :=
  match p.letters with
  | [] => []
  | (a, k) :: xs => (merge p.endpoint a, k) :: xs

theorem KernelPath.multiply_length (merge : α → α → α) (p q : KernelPath α κ) :
    (p.multiply merge q).letters.length = p.letters.length + q.letters.length := by
  cases hq : q.letters with
  | nil => simp only [KernelPath.multiply, hq, List.length_nil, Nat.add_zero]
  | cons x xs =>
    rcases x with ⟨a, k⟩
    simp only [KernelPath.multiply, hq, List.length_append, List.length_cons]

theorem KernelPath.close_length (merge : α → α → α) (p : KernelPath α κ) :
    (p.close merge).length = p.letters.length := by
  cases hp : p.letters with
  | nil => simp only [KernelPath.close, hp]
  | cons x xs => rcases x with ⟨a, k⟩; simp only [KernelPath.close, hp, List.length_cons]

theorem KernelPath.value_multiply [Monoid A] (merge : α → α → α)
    (m : α → A) (k : κ → A) (hm : ∀ a b, m (merge a b) = m a * m b)
    (p q : KernelPath α κ) :
    (p.multiply merge q).value m k = p.value m k * q.value m k := by
  cases hq : q.letters with
  | nil =>
    simp only [KernelPath.multiply, hq, KernelPath.value, kernelWord,
      List.map_nil, List.prod_nil, one_mul, hm, mul_assoc]
  | cons x xs =>
    rcases x with ⟨a, j⟩
    simp only [KernelPath.multiply, hq, KernelPath.value, kernelWord,
      List.map_append, List.prod_append, List.map_cons, List.prod_cons, hm, mul_assoc]

theorem KernelPath.word_close [Monoid A] (merge : α → α → α)
    (m : α → A) (k : κ → A) (hm : ∀ a b, m (merge a b) = m a * m b)
    (p : KernelPath α κ) (hp : p.letters ≠ []) :
    kernelWord m k (p.close merge) = m p.endpoint * kernelWord m k p.letters := by
  cases he : p.letters with
  | nil => exact (hp he).elim
  | cons x xs =>
    rcases x with ⟨a, j⟩
    simp only [KernelPath.close, he, kernelWord, List.map_cons, List.prod_cons, hm, mul_assoc]

def KernelPath.collapse (merge : α → α → α) (p : KernelPath α κ)
    (ps : List (KernelPath α κ)) : KernelPath α κ :=
  ps.foldl (KernelPath.multiply merge) p

theorem KernelPath.value_collapse [Monoid A] (merge : α → α → α)
    (m : α → A) (k : κ → A) (hm : ∀ a b, m (merge a b) = m a * m b)
    (p : KernelPath α κ) (ps : List (KernelPath α κ)) :
    (p.collapse merge ps).value m k =
      p.value m k * (ps.map (fun q => q.value m k)).prod := by
  induction ps generalizing p with
  | nil => exact (mul_one _).symm
  | cons q ps ih =>
    change ((p.multiply merge q).collapse merge ps).value m k = _
    rw [ih, KernelPath.value_multiply merge m k hm]
    simp only [List.map_cons, List.prod_cons, mul_assoc]

theorem KernelPath.collapse_length (merge : α → α → α)
    (p : KernelPath α κ) (ps : List (KernelPath α κ)) :
    (p.collapse merge ps).letters.length =
      p.letters.length + (ps.map (fun q => q.letters.length)).sum := by
  induction ps generalizing p with
  | nil => exact (Nat.add_zero _).symm
  | cons q ps ih =>
    change ((p.multiply merge q).collapse merge ps).letters.length = _
    rw [ih, KernelPath.multiply_length]
    simp only [List.map_cons, List.sum_cons, Nat.add_assoc]

theorem KernelPath.collapse_length_ge (merge : α → α → α)
    (p : KernelPath α κ) (ps : List (KernelPath α κ))
    (hp : 1 ≤ p.letters.length) (hps : ∀ q ∈ ps, 1 ≤ q.letters.length) :
    1 + ps.length ≤ (p.collapse merge ps).letters.length := by
  rw [KernelPath.collapse_length]
  have hs : ps.length ≤ (ps.map (fun q => q.letters.length)).sum := by
    induction ps with
    | nil => exact le_rfl
    | cons q ps ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hq := hps q List.mem_cons_self
      have ht := ih (fun r hr => hps r (List.mem_cons_of_mem q hr))
      omega
  omega

section Trace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem KernelPath.trace_close (merge : α → α → α)
    (m : α → H →L[ℂ] H) (k : κ → H →L[ℂ] H)
    (hm : ∀ a b, m (merge a b) = m a * m b)
    (p : KernelPath α κ) (hp : p.letters ≠ [])
    (ht : IsTraceClass (kernelWord m k p.letters)) :
    IsTraceClass (p.value m k) ∧ IsTraceClass (kernelWord m k (p.close merge)) ∧
      operatorTrace (p.value m k) = operatorTrace (kernelWord m k (p.close merge)) := by
  have he := KernelPath.word_close merge m k hm p hp
  refine ⟨ht.comp_right (m p.endpoint), he ▸ ht.comp_left (m p.endpoint), ?_⟩
  rw [he]
  exact (operatorTrace_cyclic ht (m p.endpoint)).symm

end Trace

end HighDimensionalNeumannPolya
