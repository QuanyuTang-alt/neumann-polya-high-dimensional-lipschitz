module

public import HighDimensionalNeumannPolya.TrialBand
public import HighDimensionalNeumannPolya.SourceAngularCommutators

/-! The whole-space integral version of the angular commutator bound.
It also controls losses at the edge of a compressed momentum band. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

def commPower (v : Point d → ℂ) (f : Point d → ℝ) :=
  ∫⁻ ξ, ∫⁻ η, ENNReal.ofReal ((f ξ - f η)^2 * ‖𝓕 v (ξ-η)‖^2)

theorem commPower_position (Ω : Opens (Point d)) (hf : volume (Ω : Set (Point d)) < ∞)
    (m : BoundedSymbol (Point d)) (f : Point d → ℝ) (h : ∀ x, m.symbol x = f x) :
    commPower (positionIndicator Ω) f = hilbertSchmidtSq (positionCommutator Ω m) := by
  rw [positionCommutator_hilbertSchmidtSq_eq Ω hf]
  simp only [commPower,positionKernel,h,← Complex.ofReal_sub,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

def RootCommutators (ε : ℝ≥0) (K t : ℝ) (d : ℕ) :=
  ∀ C : GridSource d, 0 < volume (C.Ω : Set (Point d)) →
    ∀ M : ℝ, ∀ f : Point d → ℝ, PhysicalSourceSupported ε t f → ContDiff ℝ 1 f →
      SourcePolynomialControl ε t 1 M f → ∀ s : Finset (Fin d), PhysicalBandSupported s f →
        PhysicalLowerSupported (physicalLayerCoordinate ε t) 0 f →
        commPower (positionIndicator C.Ω) (physicalRealSymbol f) ≤ ENNReal.ofReal
          (M^2 * K * Real.exp (-(s.card:ℝ)/32) * (C.S*unitWeyl d))

theorem rootCommutators_eventually (ε : ℝ≥0) {T : ℝ} (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ d : ℕ in Filter.atTop,
      ∀ t, 0 ≤ t → t ≤ T → RootCommutators ε K t d := by
  obtain ⟨K,hK,D,hD⟩ := uniform_source_angular_lower_commutator ε hT 1
  refine ⟨K,hK,?_⟩
  filter_upwards [Filter.eventually_ge_atTop D] with d hd t ht ht' C hp M f hs hf hc s hb hl
  have hh := hD d hd C.Ω C.fin hp t ht ht' M 0 f hs hf hc s hb hl
  rw [commPower_position C.Ω C.fin (sourcePolynomialBoundedSymbol hf hs) _
    (fun _ => rfl),GridSource.S,surfaceVolume_eq C.Ω C.fin hp,unitWeyl]
  refine hh.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [mul_zero,zero_sub,neg_div]
  ring

theorem RootCommutators.root {ε : ℝ≥0} {K t a : ℝ} (h : RootCommutators ε K t d)
    (ha : 0 < a) (C : GridSource d) (hp : 0 < volume (C.Ω : Set (Point d))) :
    commPower (positionIndicator C.Ω) (frozenRootSymbol ε a t) ≤ ENNReal.ofReal
      (sourcePhysicalRootConstant ε a ha ^ 2 * K * (C.S*unitWeyl d)) := by
  have hs : PhysicalSourceSupported (d:=d) ε t (physicalRootSymbol ε a t) :=
    physicalRootSymbol_source_zero ε ha t
  have hb : PhysicalBandSupported (∅ : Finset (Fin d)) (physicalRootSymbol ε a t) :=
    fun _ hx => (hx (fun _ hi => (Finset.notMem_empty _ hi).elim)).elim
  have hl : PhysicalLowerSupported (d:=d) (physicalLayerCoordinate ε t) 0
      (physicalRootSymbol ε a t) := by
    intro y hy
    have hr := regularization_nonneg ε (momentumToFrequency y)
    rw [← physicalRegularization_physicalMomentum,physicalMomentum_momentumToFrequency] at hr
    unfold physicalLayerCoordinate at hy
    exact FrozenTrial.cutoffRoot_zero ha (by linarith)
  have he : physicalRealSymbol (d:=d) (physicalRootSymbol ε a t) = frozenRootSymbol ε a t := by
    funext ξ
    rw [physicalRealSymbol,physicalRootSymbol,physicalXSymbol_physicalMomentum]
    rfl
  have hu := h C hp _ _ hs (contDiff_physicalRootSymbol ε ha t)
    (sourcePolynomialControl_root ε ha t) ∅ hb hl
  simpa only [he,Finset.card_empty,Nat.cast_zero,neg_zero,zero_div,Real.exp_zero,mul_one] using hu

end HighDimensionalNeumannPolya
