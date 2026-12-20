module

public import HighDimensionalNeumannPolya.FreeDiagonalMatrix

/-! The pair estimate in operator form. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)

variable {d : ℕ} {ι ι' H G K J : Type} [Fintype ι] [Fintype ι']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [FiniteDimensional ℂ K] [FiniteDimensional ℂ J]
  {ε : ℝ≥0} {t eig : ℝ}

namespace FreeDiagonal
variable (D : FreeDiagonal d ι H) (E : FreeDiagonal d ι' G)

def Gap (k : Fin d) (g : ℝ) (A : G →L[ℂ] H) : Prop :=
  ∀ i j, ⟪D.b i,A (E.b j)⟫_ℂ ≠ 0 → g ≤ |(D.y i - E.y j) k|

theorem diagonal_pair_average (C : K →L[ℂ] H) (R : J →L[ℂ] G)
    (hd : 24 ≤ d) (hε : 0 < (ε:ℝ)) (hε' : (ε:ℝ) ≤ 1) (ht : 0 < t) (heig : 1/2 ≤ eig)
    {U : J →L[ℂ] K} (hu : ‖U‖ ≤ 1)
    {b L : ℝ} (hb : 0 < b) (hL : 4 ≤ L)
    (hy : ∀ i, ‖D.y i‖ + 8 ≤ L) (hz : ∀ j, ‖E.y j‖ + 8 ≤ L)
    (k : Fin d) {g : ℝ} (hg : 0 < g)
    (hgap : D.Gap E k g (columnInteraction C U R)) :
    (∫ r, capNorm ((compressedResolvent (D.matrix ε t eig r) C).comp
      (U.comp (compressedResolvent (E.matrix ε t eig r) R))) ∂primaryLaw d ε) ≤
      primaryPairCost d ε t b L g (hilbertSchmidtNorm C ^ 2 + hilbertSchmidtNorm R ^ 2)
        (hilbertSchmidtNorm (columnInteraction C U R) ^ 2) := by
  have : Nonempty (Fin d) := ⟨k⟩
  have hl : (D.packet C).linkMass (E.packet R) U Finset.univ Finset.univ =
      hilbertSchmidtNorm (columnInteraction C U R)^2 :=
    (columnInteraction_hs_entries D.b E.b C R U).symm
  rw [← hl, ← D.packet_mass C, ← E.packet_mass R]
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    ((D.packet C).primary_pair_average (E.packet R) hd hε hε' ht heig hu Finset.univ
      Finset.univ hb hL (fun i _ => hy i) (fun j _ => hz j) k hg ?_)
  · filter_upwards [D.regular hε hε' ht heig, E.regular hε hε' ht heig] with r h₁ h₂
    rw [D.packet_eq C h₁,E.packet_eq R h₂]
    rfl
  · intro i j hij
    refine hgap i j ?_
    rw [columnInteraction, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left]
    exact hij

end FreeDiagonal
end HighDimensionalNeumannPolya
