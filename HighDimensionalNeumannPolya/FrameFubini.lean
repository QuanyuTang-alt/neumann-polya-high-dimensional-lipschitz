module

public import HighDimensionalNeumannPolya.FrameThresholdAverage
public import HighDimensionalNeumannPolya.OriginalSmoothFrameAverages
public import HighDimensionalNeumannPolya.SharpIntegratedUpper

/-! Average the threshold comparison over the Haar frame and return
to the smooth trace in the order used for the time integral. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {ε : ℝ≥0} {t l : ℝ} {A : Set (Point d)}
  {R : ℕ → Quadrature A}
namespace NormalizedDomain
variable (X : NormalizedDomain) {a u v : ℝ} (ε : ℝ≥0) (ha : 0 < a) (ht : 0 < t)
  (p : OrdinaryFrozenParameters X.d ε) (U : OrthogonalFrame X.d)
variable {δ T η : ℝ}

def smoothTrace (u v : ℝ) (p : OrdinaryFrozenParameters X.d ε) :=
  originalSquareSmoothFrameRelativeTrace X.Ω.domain ε ha ht p.2.property.1
    p.1.val p.1.property (intervalStep u v)

set_option maxHeartbeats 600000 in
theorem step_bound (hε : 0 < (ε:ℝ)) (hu : 1/2 ≤ u) (huv : u < v)
    {G : OrthogonalFrame X.d → ℝ} (hi : Integrable G (frameAverage X.d))
    (hg : (∫ U, G U ∂frameAverage X.d) ≤ η*X.B)
    (hc : ∀ (U : OrthogonalFrame X.d) (s : ℝ), s ∈ Icc u v →
      (X.unity.rotate U).relativeCount ε ha ht s ≤ X.N - X.W + G U)
    {K : ℝ} (hK : ∀ p, Integrable (X.smoothTrace ε ha ht u v p) (frameAverage X.d) ∧
      ∀ U, ‖X.smoothTrace ε ha ht u v p U‖ ≤ K) :
    Integrable (X.frameStep ε ha ht u v) (admissibleLaw X.d ε) ∧
      (∫ p, X.frameStep ε ha ht u v p ∂admissibleLaw X.d ε) ≤ X.N - X.W + η * X.B := by
  let := admissibleLaw_probability X.d hε
  let F := X.smoothed ε ha ht u v
  have hj : Integrable (Function.uncurry F) ((admissibleLaw X.d ε).prod (frameAverage X.d)) :=
    (integrable_const K).mono' (X.smoothed_measurable ε ha ht hu huv).aestronglyMeasurable
      (Eventually.of_forall fun z =>
        (Real.norm_eq_abs _).trans_le ((Complex.abs_re_le_norm _).trans ((hK z.1).2 z.2)))
  have he : X.frameStep ε ha ht u v = fun p => ∫ U, F p U ∂frameAverage X.d := by
    funext p
    exact (integral_re (hK p).1).symm
  rw [he,integral_integral_swap (f:=F) hj]
  refine ⟨hj.integral_prod_left,(integral_mono hj.integral_prod_right
    ((integrable_const (X.N-X.W)).add hi) (fun U => X.smoothed_le ε ha ht U hε hu huv (hc U))).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl hg

def HasMeanComparison (ε : ℝ≥0) (ha : 0 < a) (hδ : 0 < δ) (T u v η : ℝ) : Prop :=
  ∃ G : OrthogonalFrame X.d → ℝ, Integrable G (frameAverage X.d) ∧
    (∫ U, G U ∂frameAverage X.d) ≤ η*X.B ∧
    ∀ (U : OrthogonalFrame X.d) (t : ℝ) (ht : δ ≤ t), t ≤ T →
      ∀ s ∈ Icc u v, (X.unity.rotate U).relativeCount ε ha (hδ.trans_le ht) s ≤ X.N - X.W + G U

theorem eventual_frame_bound (hε : 0 < (ε:ℝ)) (hδ : 0 < δ) (hδT : δ ≤ 2*T)
    (hu : 1/2 ≤ u) (huv : u < v) (η : ℝ) :
    ∃ D : ℕ, ∀ X : NormalizedDomain, D ≤ X.d →
      X.HasMeanComparison ε ha hδ (2*T) u v η → X.HasFrameBound ε ha hδ T u v η := by
  obtain ⟨h₀,h₁,h₂⟩ := intervalStep_zero_jets (by linarith : 0 < u) huv
  obtain ⟨K,D,_,hK⟩ := uniform_originalSquareSmoothFrame_integrable (intervalStep_smooth u v)
    (intervalStep_compact huv) h₀ h₁ h₂ ε ha hδ hδT
  refine ⟨D,?_⟩
  intro X hd h
  obtain ⟨G,hi,hg,hc⟩ := h
  refine ⟨_,admissibleLaw_probability _ hε,?_⟩
  intro t ht
  exact X.step_bound ε ha (hδ.trans_le ht.1) hε hu huv hi hg
    (fun U => hc U t ht.1 ht.2) (K:=K*X.B) (fun p => by
      rw [X.B_eq]
      exact hK _ hd _ X.Ω.volume_lt_top X.Ω.volume_pos t ht.1 ht.2 p.2.val
        p.2.property.1 p.2.property.2 p.1.val p.1.property)

end NormalizedDomain
end HighDimensionalNeumannPolya
