module

public import HighDimensionalNeumannPolya.GridRowMass
public import HighDimensionalNeumannPolya.GridPowerComparison

/-! The finite comparison specialized to the actual quadrature. The
input bounds below involve only scalar moments and one trace. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
namespace GridBand
variable {d : ℕ} {ι H : Type} [Fintype ι] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {D : GridBand d ι H} {C : GridSource d} {f h : ι → ℝ} {g R M N m : ℝ}
variable {w a q t l : ℝ} {ε : ℝ≥0}
  {A : SignedSlot d → ℝ} {F : SignedSlot d → SignedSlot d → PrimaryRotationFactor d → ℝ}

def firstHS (D : GridBand d ι H) (C : GridSource d) (ε : ℝ≥0) (a t : ℝ)
    (i : SignedSlot d) (p : PrimaryRotationFactor d) :=
  let u := gridRoot ε a t D.y
  D.lineHS C (D.endWeight ε a t i) (u*u) p

def lastHS (D : GridBand d ι H) (C : GridSource d) (ε : ℝ≥0) (a t : ℝ)
    (i : SignedSlot d) := D.endHS C (D.endWeight ε a t i)

structure Estimates (D : GridBand d ι H) (C : GridSource d) (ε : ℝ≥0) (a t g w m : ℝ)
    (A : SignedSlot d → ℝ) (F : SignedSlot d → SignedSlot d → PrimaryRotationFactor d → ℝ) :
    Prop where
  coarse : D.Coarse C w
  loss : TraceCap d 200 (C.S*w) (D.rootLoss C ε a t)
  tail : 0 ≤ m
  p : GridFarBound D.b D.y g (D.mat C.p) m
  q : GridFarBound D.b D.y g (D.mat C.q) m
  r : ∀ i, GridFarBound D.b D.y g (D.mat (C.r i)) m
  mass : ∀ i, D.RowMass ε a t i (A i)
  size : ∀ i j, PowerCap d 3 w (A i*A j)
  nonneg : ∀ i j p, 0 ≤ F i j p
  charges : ∀ i j p, C.small g (A i*A j) p.1.1 +
    D.firstHS C ε a t i p * D.lastHS C ε a t j +
    D.firstHS C ε a t j p * D.lastHS C ε a t i +
    farPrice d ((d:ℝ)^300) m ≤ F i j p

namespace Estimates
variable (H₀ : D.Estimates C ε a t g w m A F)
include H₀

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem bounds (hg : 0 < g) : D.Bounds C g ((d:ℝ)^300) m :=
  ⟨hg,by positivity,fun i j => (H₀.coarse.coord i j).trans
    (le_self_pow₀ (by linarith only [H₀.coarse.two]) (by decide)),
    H₀.tail,H₀.p,H₀.q,H₀.r,H₀.coarse.norm.trans (by norm_num)⟩

set_option maxHeartbeats 1250000 in
theorem compare (h : GridCostRange d ε q) (v : GridWindow d ε a q t l)
    (hg : 0 < g) (hg' : g ≤ 1) (hi : g⁻¹ ≤ d) (f : Bool) :
    |(primary H₀.coarse v).trialDifference (D.trial C ε a t) f| ≤
      (d:ℝ)⁻¹*(C.S*w) + 2*slotCharges ε q F + (d:ℝ)^199999*m^2 := by
  have hc := H₀.coarse
  refine PrimaryGrid.compare_powers (G:=primary H₀.coarse v) h rfl (primary_central _ v)
    (D.trial_self C ε a t) ?_ H₀.nonneg (mul_nonneg C.S_nonneg hc.nonneg) H₀.tail
    hc.norm _ (hc.row_reference v H₀.loss) hg hi f
  intro i j _ p
  have he := hc.endpoints v (H₀.mass i) (H₀.mass j)
  exact (he.split (H₀.bounds hg) p).mono (H₀.charges i j p)
    (hc.totalTrace_cap h hg hg' hi (H₀.size i j)).bound (totalHS_cap h H₀.tail).bound

end Estimates
end GridBand
end HighDimensionalNeumannPolya
