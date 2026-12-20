module

public import HighDimensionalNeumannPolya.GridPrecisionCosts

/-! The scalar quadrature tests needed at a single frame. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
namespace GridPrecision
variable {P : GridPrecision} {C : GridSource d} {w g z : ℝ} {U : OrthogonalFrame d}
variable {ι H : Type} [Fintype ι] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {D : GridBand d ι H} {a q t l : ℝ} {ε : ℝ≥0}

def TailTest (P : GridPrecision) (C : GridSource d) (w : ℝ) (U : OrthogonalFrame d)
    (D : GridBand d ι H) (v : Point d → ℂ) : Prop :=
  ∀ k : Fin d, gridCoordinateMoment D.b (gridAxis D.y k) (D.mat v) gridHighOrder ≤
    P.K*w*C.far P.a gridHighOrder U

structure Accurate (P : GridPrecision) (C : GridSource d) (w : ℝ) (U : OrthogonalFrame d)
    (D : GridBand d ι H) (ε : ℝ≥0) (a t : ℝ) : Prop where
  coarse : D.Coarse (C.rotate U) w
  loss : TraceCap d 200 (C.S*w) (D.rootLoss (C.rotate U) ε a t)
  moments :
    P.TailTest C w U D (C.rotate U).p ∧
    P.TailTest C w U D (C.rotate U).q ∧
    ∀ j, P.TailTest C w U D ((C.rotate U).r j)
  mass : ∀ i, D.RowMass ε a t i (P.size w i)
  line : ∀ i p, (D.firstHS (C.rotate U) ε a t i p)^2 ≤
    (slotDecay P.b i)^2*(P.K*w*C.line P.a p.1.1 U)
  last : ∀ i, (D.lastHS (C.rotate U) ε a t i)^2 ≤ (slotDecay P.b i)^2*(P.K*w*C.S)

theorem TailTest.bound (s : GridSmallScale d g z) (hw : 0 ≤ w) {v : Point d → ℂ}
    (h : P.TailTest C w U D v) :
    GridFarBound D.b D.y g (D.mat v) (Real.sqrt (P.remainder C w g U)) := by
  refine GridFarBound.of_moments s.pos gridHighOrder (Real.sqrt_nonneg _) fun j => ?_
  rw [Real.sq_sqrt (P.remainder_nonneg C w g hw U),remainder,← mul_assoc,
    ← mul_pow,mul_inv_cancel₀ s.pos.ne',one_pow,one_mul]
  exact h j

theorem Accurate.estimates (s : GridSmallScale d g z) (hK : P.K ≤ d)
    (h : P.Accurate C w U D ε a t) :
    D.Estimates (C.rotate U) ε a t g w (Real.sqrt (P.remainder C w g U))
      (P.size w) (P.charge C w g z U) := by
  have hw := h.coarse.nonneg
  obtain ⟨hp, hq, hr⟩ := h.moments
  refine ⟨h.coarse,by rw [C.rotate_S]; exact h.loss,Real.sqrt_nonneg _,
    hp.bound s hw,hq.bound s hw,fun j => (hr j).bound s hw,h.mass,
    P.size_cap w h.coarse.two hK hw,P.charge_nonneg C w g z s hw U,fun i j p => ?_⟩
  exact price_bound s hw U i j p (hs_product s hw _ _ _ (h.line i p) (h.last j))
    (hs_product s hw _ _ _ (h.line j p) (h.last i))

def deviation (P : GridPrecision) (C : GridSource d) (ε : ℝ≥0) (q w g z : ℝ)
    (U : OrthogonalFrame d) :=
  (d:ℝ)⁻¹*(C.S*w) + 2*slotCharges ε q (P.charge C w g z U) +
    (d:ℝ)^199999 * P.remainder C w g U

theorem Accurate.compare (s : GridSmallScale d g z) (hK : P.K ≤ d)
    (h : P.Accurate C w U D ε a t) (hr : GridCostRange d ε q)
    (v : GridWindow d ε a q t l) (f : Bool) :
    |(GridBand.primary h.coarse v).trialDifference (D.trial (C.rotate U) ε a t) f| ≤
      P.deviation C ε q w g z U := by
  have he := (h.estimates s hK).compare hr v s.pos s.le s.inv f
  rw [Real.sq_sqrt (P.remainder_nonneg C w g h.coarse.nonneg U),C.rotate_S] at he
  exact he

end GridPrecision
end HighDimensionalNeumannPolya
