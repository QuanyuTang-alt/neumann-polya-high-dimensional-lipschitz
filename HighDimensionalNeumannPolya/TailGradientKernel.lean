module

public import HighDimensionalNeumannPolya.TailBlock

/-! The free energy divided difference is the sum of the left and
right momentum terms applied to the Fourier transform of the gradient. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {q : ℝ} {Ω : Opens (Point d)}
namespace TailComm
variable {T δ M : ℝ}
open SurfaceBand
variable (Ω : Opens (Point d)) (hf : volume (Ω : Set (Point d)) < ∞)
  {l r : BoundedSymbol (Point d)}

def p (T : ℝ) (i : Fin d) :=
  shellMomentumSymbol (supportedMomentumShellTime (d:=d) 0 T) i

theorem p_eq (i : Fin d) {ξ : Point d} (h : 0 < shellX d T ξ) :
    (p T i).symbol ξ = (physicalMomentum ξ i : ℂ) := by
  exact shellMomentumSymbol_of_pos _ _ _ (frozenSupport_largerShell_pos 0 T ξ
    (by rw [frozenXSymbol_zero_eq_shellX];exact h.le))

theorem diff_sq (ξ η : Point d) :
    (∑ i : Fin d, ((physicalMomentum ξ i : ℂ)+(physicalMomentum η i : ℂ)) *
      (physicalMomentum (ξ-η) i : ℂ)) = ((shellX d 0 η - shellX d 0 ξ : ℝ):ℂ) := by
  have hs : physicalMomentum (ξ-η) = physicalMomentum ξ - physicalMomentum η :=
    smul_sub _ _ _
  rw [hs]
  simp only [PiLp.sub_apply,Complex.ofReal_sub,← sq_sub_sq,Finset.sum_sub_distrib]
  simp only [shellX,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,Complex.ofReal_sub,
    Complex.ofReal_sum,Complex.ofReal_pow]
  ring

def g (i : Fin d) := fourierConjugateSymbol ((grad Ω hf).component i)

theorem g_rows (i : Fin d) :
    HasHilbertRows (g Ω hf i)
      (fun ξ η => 𝓕 ((grad Ω hf).component i).symbol (ξ-η)) := by
  have hi := (grad Ω hf).component_integrable (grad_cost Ω hf).1 i
  exact HasHilbertRows.spatial _ hi (integrableBoundedSymbol_memLp _ hi)
    (fun _ => Complex.conj_ofReal _)

def blockTerm (ξ η : Point d) (i : Fin d) :=
  ((physicalMomentum ξ i : ℂ)+(physicalMomentum η i : ℂ)) * (physicalMomentum (ξ-η) i : ℂ)

def pair (T : ℝ) (l r : BoundedSymbol (Point d)) (i : Fin d) :=
  l.operator volume * (p T i).operator volume * g Ω hf i * r.operator volume +
  l.operator volume * g Ω hf i * (p T i).operator volume * r.operator volume

theorem pair_rows (hl : Endpoint T l) (hr : Endpoint T r) (i : Fin d) :
    HasHilbertRows (pair Ω hf T l r i) (fun ξ η =>
      (Complex.I * blockTerm ξ η i) * (l.symbol ξ * r.symbol η *
        𝓕 (symbol Ω hf).symbol (ξ-η))) := by
  have ha := ((g_rows Ω hf i).left (p T i)).sandwich l r
  have hb := ((g_rows Ω hf i).left l).right (p T i)
  have hc := ha.add (hb.right r)
  rw [← mul_assoc (l.operator volume) ((p T i).operator volume) (g Ω hf i)] at hc
  apply hc.congr
  intro ξ η
  by_cases h : shellX d T ξ ≤ 0
  · simp [hl.out ξ h]
  by_cases k : shellX d T η ≤ 0
  · simp [hr.out η k]
  rw [p_eq i (lt_of_not_ge h),p_eq i (lt_of_not_ge k),fourier_grad]
  unfold blockTerm
  ring

theorem block_identity (hl : Endpoint T l) (hr : Endpoint T r) :
    Complex.I • block Ω hf T l r = ∑ i, pair Ω hf T l r i := by
  apply ((block_rows Ω hf hl hr).smul Complex.I).unique
  apply (HasHilbertRows.sum Finset.univ (pair_rows Ω hf hl hr)).congr
  intro ξ η
  rw [← Finset.sum_mul,← Finset.mul_sum]
  unfold blockTerm
  rw [diff_sq,blockKernel]
  ring

end TailComm
end HighDimensionalNeumannPolya
