module

public import HighDimensionalNeumannPolya.SourceLayerCyclicWords
public import HighDimensionalNeumannPolya.SourceMiddlePathBudgets
public import HighDimensionalNeumannPolya.SourceLayerPaths

/-!
Polynomial majorants for the actual cyclic-prefix trace budgets.
Every other factor has its proved layer value bound and a uniform
commutator coefficient. No operator bound is supplied as a premise.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourceLayerPairBounded {ε : ℝ≥0} {t : ℝ} (C : ℝ) (N M : ℕ)
    (u : SupportedComplexSourceFactor ε t d × ℕ) : Prop :=
  u.1.factor.bound ≤ C ∧ u.1.factor.degree ≤ N ∧ u.2 ≤ M

theorem sourcePrefixBound_le {ε : ℝ≥0} {t C : ℝ} (hC : 1 ≤ C)
    (a : SupportedComplexSourceFactor ε t d) (ha : a.factor.bound ≤ C)
    (as : List (SupportedComplexSourceFactor ε t d))
    (hb : ∀ b ∈ as, b.factor.bound ≤ C) (L : ℕ) (hlen : as.length ≤ L) (n : ℕ) :
    complexSourceWordBound (sourcePrefixFactors a as n) ≤ (2 * C) ^ (L + 1) := by
  apply (complexSourceWordBound_le_pow hC _ (by
    intro b hb'
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact ha
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb'
      exact hb v (List.mem_of_mem_take hv))).trans
  apply pow_le_pow_right₀ (by linarith : 1 ≤ 2 * C)
  change ((as.take n).map SupportedComplexSourceFactor.factor).length + 1 ≤ L + 1
  simp only [List.length_map, List.length_take]
  omega

theorem sourceLayerCommutatorBudget_le (ε K : ℝ≥0) {t C : ℝ}
    (a : SupportedComplexSourceFactor ε t d) (ha : a.factor.bound ≤ C) (n : ℕ) :
    (sourceLayerCommutatorBudget ε K a ∅ n : ℝ) ≤ C * Real.sqrt (K : ℝ) := by
  have he : Real.exp (-(fullWeightExponent ε) * (n : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (fullWeightExponent_pos ε).le) (Nat.cast_nonneg n))
  have hs : Real.sqrt ((K : ℝ) * Real.exp (-(fullWeightExponent ε) * (n : ℝ))) ≤
      Real.sqrt (K : ℝ) :=
    Real.sqrt_le_sqrt (by simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left he K.coe_nonneg))
  change a.factor.bound *
    Real.sqrt ((K : ℝ) * Real.exp (-(fullWeightExponent ε) * (n : ℝ) -
      (Finset.card (∅ : Finset (Fin d)) : ℝ) / 32)) ≤ _
  simp only [Finset.card_empty, Nat.cast_zero, zero_div, sub_zero]
  exact mul_le_mul ha hs (Real.sqrt_nonneg _) (a.factor.bound_nonneg.trans ha)

theorem sourceLayerProjectionFactors_source_bounds (ε K : ℝ≥0) {t C : ℝ}
    (hC : 0 ≤ C) (N M : ℕ) (hd : 2 ≤ d)
    (as : List (SupportedComplexSourceFactor ε t d × ℕ))
    (ha : ∀ u ∈ as, sourceLayerPairBounded C N M u) :
    ∀ a ∈ (sourceLayerProjectionFactors ε K hd as).map SourceProjectionFactor.source,
      a.factor.bound ≤ sourceLayerControlBound ε C := by
  intro a ha'
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha'
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
  exact source_layer_control_bound hC u.1 (ha u hu).1 u.2

theorem sourceLayerProjectionFactors_letter_bounds (ε K : ℝ≥0) {t C : ℝ}
    (hC : 0 ≤ C) (N M : ℕ) (hd : 2 ≤ d)
    (as : List (SupportedComplexSourceFactor ε t d × ℕ))
    (ha : ∀ u ∈ as, sourceLayerPairBounded C N M u) :
    ∀ u ∈ sourceLayerProjectionFactors ε K hd as,
      (u.budgeted.letter.bound : ℝ) ≤ 1 + sourceLayerControlBound ε C * ((M : ℝ) + 3) ^ N ∧
        (u.budgeted.letter.commutatorBound : ℝ) ≤ 1 + C * Real.sqrt (K : ℝ) := by
  intro u hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  obtain ⟨hb, hdegree, hn⟩ := ha v hv
  constructor
  · change v.1.factor.bound * ((v.2 : ℝ) + 3) ^ v.1.factor.degree ≤ _
    have hn' : (v.2 : ℝ) ≤ M := by exact_mod_cast hn
    have hpow : ((v.2 : ℝ) + 3) ^ v.1.factor.degree ≤ ((M : ℝ) + 3) ^ N :=
      (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
        (pow_le_pow_right₀ (by have h := Nat.cast_nonneg (α := ℝ) M; linarith) hdegree)
    have h := mul_le_mul (hb.trans (sourceLayerControlBound_ge ε hC)) hpow
      (pow_nonneg (by positivity : (0 : ℝ) ≤ (v.2 : ℝ) + 3) _)
        (zero_le_one.trans (sourceLayerControlBound_ge_one ε hC))
    linarith only [h]
  · change (sourceLayerCommutatorBudget ε K v.1 ∅ v.2 : ℝ) ≤ _
    exact (sourceLayerCommutatorBudget_le ε K v.1 hb v.2).trans (by linarith)

def sourceCyclicPolynomialBudget (ε K : ℝ≥0) (C : ℝ) (N L : ℕ) (M : ℝ) : ℝ :=
  ((L : ℝ) + 1) * (2 * sourceLayerControlBound ε C) ^ (L + 1) *
    (1 + C * Real.sqrt (K : ℝ)) *
      (1 + sourceLayerControlBound ε C * (M + 3) ^ N) ^ L

theorem sourceCyclicPolynomialBudget_polynomial (ε K : ℝ≥0) (C : ℝ) (N L : ℕ) :
    CutoffPolynomialBound (sourceCyclicPolynomialBudget ε K C N L) :=
  (CutoffPolynomialBound.const _).mul
    (((CutoffPolynomialBound.const 1).add
      ((CutoffPolynomialBound.const (sourceLayerControlBound ε C)).mul
        ((CutoffPolynomialBound.id.add (CutoffPolynomialBound.const 3)).pow N))).pow L)

theorem sourceCyclicPolynomialBudget_nonneg (ε K : ℝ≥0) {C M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (N L : ℕ) :
    0 ≤ sourceCyclicPolynomialBudget ε K C N L M := by
  unfold sourceCyclicPolynomialBudget
  have hC' := zero_le_one.trans (sourceLayerControlBound_ge_one ε hC)
  positivity

theorem sourceCyclicTraceBudget_le (ε K : ℝ≥0) {t C : ℝ}
    (hC : 0 ≤ C) (N L M : ℕ) (hd : 2 ≤ d)
    (a : SupportedComplexSourceFactor ε t d) (ha : a.factor.bound ≤ C) (n : ℕ)
    (as : List (SupportedComplexSourceFactor ε t d × ℕ)) (hlen : as.length ≤ L)
    (hb : ∀ u ∈ as, sourceLayerPairBounded C N M u) :
    let us := sourceLayerProjectionFactors ε K hd as
    prefixTraceBudget (fun n _ => n + 1)
      (fun k => complexSourceWordBound (sourcePrefixFactors (a.layer n)
        (us.map SourceProjectionFactor.source) k))
      (fun u => u.budgeted.letter) 0 us ≤ sourceCyclicPolynomialBudget ε K C N L (M : ℝ) := by
  dsimp only
  let us := sourceLayerProjectionFactors ε K hd as
  let C' := sourceLayerControlBound ε C
  let R := 1 + C' * ((M : ℝ) + 3) ^ N
  let D := (2 * C') ^ (L + 1)
  let Q := 1 + C * Real.sqrt (K : ℝ)
  have hC' : 1 ≤ C' := sourceLayerControlBound_ge_one ε hC
  have hR : 1 ≤ R := by
    have h := mul_nonneg (zero_le_one.trans hC')
      (pow_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ) + 3) N)
    dsimp only [R]
    linarith only [h]
  have hD : 0 ≤ D := pow_nonneg (by linarith only [hC']) _
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hlen' : us.length ≤ L := by simpa only [us, sourceLayerProjectionFactors,
    List.length_map] using hlen
  have hprefix : ∀ k, 0 ≤ complexSourceWordBound
      (sourcePrefixFactors (a.layer n) (us.map SourceProjectionFactor.source) k) ∧
        complexSourceWordBound
          (sourcePrefixFactors (a.layer n) (us.map SourceProjectionFactor.source) k) ≤ D := by
    intro k
    refine ⟨complexSourceWordBound_nonneg _, ?_⟩
    exact sourcePrefixBound_le hC' _ (source_layer_control_bound hC a ha n) _
      (sourceLayerProjectionFactors_source_bounds ε K hC N M hd as hb)
      L (by simpa only [List.length_map] using hlen') k
  have h := prefixTraceBudget_le (fun n _ => n + 1)
    (fun k => complexSourceWordBound
      (sourcePrefixFactors (a.layer n) (us.map SourceProjectionFactor.source) k))
    (fun u => u.budgeted.letter) hD hQ hR hprefix us
      (sourceLayerProjectionFactors_letter_bounds ε K hC N M hd as hb) 0
  apply h.trans
  change (us.length : ℝ) * D * Q * R ^ us.length ≤ ((L : ℝ) + 1) * D * Q * R ^ L
  have hl : (us.length : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast hlen'.trans (Nat.le_succ L)
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl hD) hQ) (pow_le_pow_right₀ hR hlen')
      (pow_nonneg (zero_le_one.trans hR) _) (by positivity)

end HighDimensionalNeumannPolya
