module

public import HighDimensionalNeumannPolya.GridTestTransfer
public import HighDimensionalNeumannPolya.GridLossQuadrature

/-! Simultaneous validity of the finite comparison estimates on all
sufficiently fine partitions, at each fixed time and frame. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {ε : ℝ≥0} {a t : ℝ}
  {R : ℕ → Quadrature (trialBand (d:=d) ε t)} {C : GridSource d}
  {P : GridPrecision} {U : OrthogonalFrame d}

theorem Fine.root_loss (h : Fine R) (C : GridSource d) (a : ℝ) :
    Tendsto (fun n => traceNorm (((R n).grid C).rootLoss C ε a t))
      atTop (𝓝 (C.bandLoss ε a t)) := by
  simp_rw [Quadrature.root_loss]
  have hf := trialRoot_continuous (d:=d) ε a t
  exact ((h.single C (hf.pow 2)).mul_const _).sub
    (h.double C (powerRow_continuous C.int_p hf))

namespace GridPrecision.IntegralTests
variable (b : P.IntegralTests C U ε a t)
include b

theorem coarse (Q : Quadrature (trialBand (d:=d) ε t)) :
    (Q.grid (C.rotate U)).Coarse (C.rotate U) (unitWeyl d) := by
  have hd := b.large
  have hp : (0:ℝ) < d := by linarith
  exact ⟨b.large,b.transition,b.rotation,b.source,(unitWeyl_pos (by exact_mod_cast hp)).le,
    fun i => b.radius _ (Q.mem i),(Q.grid_mass _).trans b.volume,Q.grid_norm _⟩

theorem accurate (h : Fine R) :
    ∀ᶠ n in atTop, P.Accurate C (unitWeyl d) U ((R n).grid (C.rotate U)) ε a t := by
  obtain ⟨bp, bq, br⟩ := b.moments
  have hr : ∀ᶠ n in atTop, ∀ j, P.TailTest C (unitWeyl d) U ((R n).grid (C.rotate U))
      ((C.rotate U).r j) :=
    eventually_all.mpr fun j => (br j).transfer h ((C.rotate U).int_r j)
  filter_upwards [(h.root_loss (C.rotate U) a).eventually (ge_mem_nhds b.loss),
    bp.transfer h (C.rotate U).int_p,bq.transfer h (C.rotate U).int_q,hr,
    b.masses h,b.first_bound h,b.last_bound h] with n hl hp hq hr' hm hf he
  exact ⟨b.coarse _,⟨by linarith only [b.large],traceNorm_nonneg _,hl⟩,⟨hp, hq, hr'⟩,hm,hf,he⟩

end GridPrecision.IntegralTests
end HighDimensionalNeumannPolya
