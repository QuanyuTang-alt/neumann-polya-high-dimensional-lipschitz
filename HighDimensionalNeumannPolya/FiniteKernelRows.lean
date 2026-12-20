module

public import HighDimensionalNeumannPolya.KernelRowOperations

/-!
Finite linear combinations of actual Hilbert rows. The complex
coefficient is conjugated in the row, so the integral kernel has
the original coefficient.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem operatorAdd_rows (A B : FreeL2 d →L[ℂ] FreeL2 d)
    (a b : Point d → FreeL2 d)
    (ha : ∀ v, A v =ᵐ[volume] fun ξ => ⟪a ξ, v⟫_ℂ)
    (hb : ∀ v, B v =ᵐ[volume] fun ξ => ⟪b ξ, v⟫_ℂ)
    (v : FreeL2 d) :
    (A + B) v =ᵐ[volume] fun ξ => ⟪a ξ + b ξ, v⟫_ℂ := by
  filter_upwards [Lp.coeFn_add (A v) (B v), ha v, hb v] with ξ hs ha hb
  change (A v + B v) ξ = _
  rw [hs]
  change A v ξ + B v ξ = _
  rw [ha, hb, inner_add_left]

theorem operatorSmul_rows (c : ℂ) (A : FreeL2 d →L[ℂ] FreeL2 d)
    (a : Point d → FreeL2 d)
    (ha : ∀ v, A v =ᵐ[volume] fun ξ => ⟪a ξ, v⟫_ℂ)
    (v : FreeL2 d) :
    (c • A) v =ᵐ[volume] fun ξ => ⟪(starRingEnd ℂ) c • a ξ, v⟫_ℂ := by
  filter_upwards [Lp.coeFn_smul c (A v), ha v] with ξ hs ha
  change (c • A v) ξ = _
  rw [hs]
  change c * A v ξ = _
  rw [ha, inner_smul_left, starRingEnd_self_apply]

theorem operatorFinsetSum_rows {ι : Type*} (s : Finset ι)
    (A : ι → FreeL2 d →L[ℂ] FreeL2 d) (a : ι → Point d → FreeL2 d)
    (ha : ∀ i ∈ s, ∀ v, A i v =ᵐ[volume] fun ξ => ⟪a i ξ, v⟫_ℂ)
    (v : FreeL2 d) :
    (∑ i ∈ s, A i) v =ᵐ[volume] fun ξ => ⟪∑ i ∈ s, a i ξ, v⟫_ℂ := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty =>
    simp only [Finset.sum_empty, zero_apply, inner_zero_left]
    exact Lp.coeFn_zero _ _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have ht := fun w => ih (fun k hk => ha k (Finset.mem_insert_of_mem hk)) w
    exact (operatorAdd_rows _ _ _ _ (ha i (Finset.mem_insert_self _ _))
      ht v).trans (Eventually.of_forall fun ξ => by
        dsimp only
        rw [Finset.sum_insert hi])

theorem rowSmul_conj_kernel (c : ℂ) (a : Point d → FreeL2 d)
    (K : Point d → Point d → ℂ)
    (hK : ∀ ξ, a ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (K ξ η))
    (ξ : Point d) :
    (starRingEnd ℂ) c • a ξ =ᵐ[volume]
      fun η => (starRingEnd ℂ) (c * K ξ η) := by
  filter_upwards [Lp.coeFn_smul ((starRingEnd ℂ) c) (a ξ), hK ξ] with η hs hk
  rw [hs]
  change (starRingEnd ℂ) c * a ξ η = _
  rw [hk, map_mul]

theorem rowAdd_conj_kernel (a b : Point d → FreeL2 d)
    (K J : Point d → Point d → ℂ)
    (hK : ∀ ξ, a ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (K ξ η))
    (hJ : ∀ ξ, b ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (J ξ η))
    (ξ : Point d) :
    a ξ + b ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (K ξ η + J ξ η) := by
  filter_upwards [Lp.coeFn_add (a ξ) (b ξ), hK ξ, hJ ξ] with η hs hk hj
  rw [hs]
  change a ξ η + b ξ η = _
  rw [hk, hj, map_add]

theorem rowFinsetSum_conj_kernel {ι : Type*} (s : Finset ι)
    (a : ι → Point d → FreeL2 d) (K : ι → Point d → Point d → ℂ)
    (hK : ∀ i ∈ s, ∀ ξ, a i ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (K i ξ η))
    (ξ : Point d) :
    (∑ i ∈ s, a i ξ) =ᵐ[volume] fun η => (starRingEnd ℂ) (∑ i ∈ s, K i ξ η) := by
  classical
  induction s using Finset.induction_on generalizing ξ with
  | empty =>
    simp only [Finset.sum_empty, map_zero]
    exact Lp.coeFn_zero _ _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have ht := fun z => ih (fun k hk => hK k (Finset.mem_insert_of_mem hk)) z
    exact (rowAdd_conj_kernel _ _ _ _ (hK i (Finset.mem_insert_self _ _))
      ht ξ).trans (Eventually.of_forall fun η => by
        dsimp only
        rw [Finset.sum_insert hi])

end HighDimensionalNeumannPolya
