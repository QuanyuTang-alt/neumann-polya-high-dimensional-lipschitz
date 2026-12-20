module

public import HighDimensionalNeumannPolya.OrdinaryConditionalRow
public import HighDimensionalNeumannPolya.CentralConditionalRow
public import HighDimensionalNeumannPolya.RowLineBudget
public import HighDimensionalNeumannPolya.PrimaryAngularWeights

/-! A direction (a signed coordinate or the scalar penalty) together
with its actual conditional line and its loss in both estimates. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped NNReal
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)

abbrev RowDirection (d : ℕ) := Option (PrimaryAngularStep d)

namespace RowDirection
variable {d : ℕ} {ε : ℝ≥0} {t t₀ eig : ℝ}

def active (q : RowDirection d) (y : Point d) (m : ℝ) : Prop :=
  match q with
  | none => m = 1
  | some k => 1/16 ≤ signedPrimaryCoordinate k y

def alt (q : RowDirection d) : Point d :=
  match q with
  | none => 0
  | some k => (if k.2 then (1:ℝ) else -1) • EuclideanSpace.basisFun (Fin d) ℝ k.1

theorem alt_active (q : RowDirection d) : active q (alt q) 1 := by
  cases q with
  | none => rfl
  | some k =>
    by_cases h : k.2 <;> norm_num [active,alt,signedPrimaryCoordinate,h]

def degree (q : RowDirection d) : ℕ :=
  match q with
  | none => d
  | some k => k.1.val

theorem degree_le (q : RowDirection d) : degree q ≤ d := by
  cases q with
  | none => exact le_rfl
  | some k => exact k.1.isLt.le

def cost (q : RowDirection d) (ε : ℝ≥0) (t₀ : ℝ) : ℝ :=
  match q with
  | none => lineDensityCost (1/2) (3/2) (1/2) 1
  | some k => lineDensityCost (primaryWidths d ε k.1) 0 (t₀*(1/32)) (rowHeight t₀)

theorem cost_nonneg (q : RowDirection d) (ε : ℝ≥0) (ht : 0 < t₀) : 0 ≤ cost q ε t₀ := by
  cases q with
  | none => exact lineDensityCost_nonneg _ _ (by norm_num) one_pos
  | some _ => exact lineDensityCost_nonneg _ _ (by positivity) (rowHeight_pos ht)

def factor (ε : ℝ≥0) (t₀ : ℝ) :=
  8*primaryDensityCost 1 + (t₀*(1/32)*rowHeight t₀)⁻¹ * (4*primaryDensityCost ε)

theorem cost_le (q : RowDirection d) (he : 0 < (ε:ℝ)) (ht : 0 < t₀) :
    cost q ε t₀ ≤ factor ε t₀ * (2+(degree q:ℝ))^48 := by
  have h₁ := primaryDensityCost_nonneg zero_lt_one
  have h₂ := primaryDensityCost_nonneg he
  have h₃ := rowHeight_pos ht
  unfold factor
  cases q with
  | none =>
    apply penaltyLineCost_le.trans
    apply le_trans (b := factor ε t₀)
    · unfold factor; exact le_add_of_nonneg_right (by positivity)
    unfold factor
    exact le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (degree (d:=d) none)]))
  | some k =>
    exact (baseLineCost_le he k.1.val (by positivity : 0 < t₀*(1/32)) h₃
      (min_le_left _ _)).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (by positivity))

variable {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem conditional (q : RowDirection d) (D : PhysicalRow d ι H)
    (he : 0 < (ε:ℝ)) (he' : (ε:ℝ) ≤ 1/1000) (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (hg : 1/2 ≤ eig) (ha : ∀ i, active q (D.y i) (D.m i)) :
    ∃ (δ b κ h σ : ℝ) (s : ConditionalLaw (parametersLaw d ε) δ b),
      ConditionalRow (D.matrix ε t eig) s κ h σ ∧ lineDensityCost δ b κ h = cost q ε t₀ := by
  cases q with
  | none => exact ⟨_,_,_,_,_,_,D.central he t hg ha,rfl⟩
  | some k =>
    let σ : ℝ := if k.2 then 1 else -1
    have hs : |σ| = 1 := by unfold σ; split <;> norm_num
    exact ⟨_,_,_,_,_,_,D.ordinary he he' ht₀ ht hg k.1 hs
      (fun i => by simpa [active,signedPrimaryCoordinate,σ,ite_mul] using ha i),rfl⟩

end RowDirection
end HighDimensionalNeumannPolya
