module

public import HighDimensionalNeumannPolya.FrameCompactScalarSymbols

/-!
Uniform value and derivative bounds for an actual compact scalar coefficient.
An approximation with C1 error at most one has the same fixed budget, before
the accuracy and the polynomial coefficients are chosen.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial ContDiff InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def compactScalarC1Bound (F : (Fin 5 → ℝ) → ℝ) (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) : ℝ≥0 :=
  ⟨max (compactScalarBound F hF hc : ℝ)
    (max ((hF.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
      (hc.fderiv (𝕜 := ℝ))).choose 0), le_max_of_le_left (compactScalarBound F hF hc).coe_nonneg⟩

theorem compactScalar_value_le_C1Bound (F : (Fin 5 → ℝ) → ℝ)
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (v : Fin 5 → ℝ) :
    |F v| ≤ compactScalarC1Bound F hF hc := by
  have h : |F v| ≤ compactScalarBound F hF hc := by
    simpa only [Real.norm_eq_abs] using compactScalar_norm_le_bound F hF hc v
  exact h.trans (le_max_left _ _)

theorem compactScalar_derivative_le_C1Bound (F : (Fin 5 → ℝ) → ℝ)
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (v : Fin 5 → ℝ) :
    ‖fderiv ℝ F v‖ ≤ compactScalarC1Bound F hF hc :=
  (((hF.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))).choose_spec v).trans
      ((le_max_left _ _).trans (le_max_right _ _))

theorem compactScalar_C1_approximation_bounds
    (F : (Fin 5 → ℝ) → ℝ) (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    {G : (Fin 5 → ℝ) → ℝ} (hG : ContDiff ℝ 1 G)
    {η : ℝ} (hη : η ≤ 1)
    (hv : ∀ v, |G v - F v| ≤ η)
    (hD : ∀ v, ‖fderiv ℝ (fun w => G w - F w) v‖ ≤ η) :
    ∀ v, |G v| ≤ (compactScalarC1Bound F hF hc : ℝ) + 1 ∧
      ‖fderiv ℝ G v‖ ≤ (compactScalarC1Bound F hF hc : ℝ) + 1 := by
  intro v
  constructor
  · calc
      |G v| = |(G v - F v) + F v| := by congr 1; ring
      _ ≤ |G v - F v| + |F v| := abs_add_le _ _
      _ ≤ η + compactScalarC1Bound F hF hc :=
        add_le_add (hv v) (compactScalar_value_le_C1Bound F hF hc v)
      _ ≤ _ := by linarith only [hη]
  · have he : fderiv ℝ (fun w => G w - F w) v =
        fderiv ℝ G v - fderiv ℝ F v :=
      fderiv_sub (hG.differentiable (by norm_num) v)
        (hF.differentiable (by norm_num) v)
    calc
      ‖fderiv ℝ G v‖ = ‖(fderiv ℝ G v - fderiv ℝ F v) + fderiv ℝ F v‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖fderiv ℝ G v - fderiv ℝ F v‖ + ‖fderiv ℝ F v‖ := norm_add_le _ _
      _ ≤ η + compactScalarC1Bound F hF hc :=
        add_le_add (he ▸ hD v) (compactScalar_derivative_le_C1Bound F hF hc v)
      _ ≤ _ := by linarith only [hη]

variable {d : ℕ}

theorem frameCompactScalarSymbol_norm_le (ε : ℝ≥0) (t : ℝ)
    (r : Point d) (F : (Fin 5 → ℝ) → ℝ) (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) {M : ℝ} (hv : ∀ v, |F v| ≤ M)
    (U : OrthogonalFrame d) (ξ : Point d) :
    ‖(frameCompactScalarSymbol ε t r F hF hc U).symbol ξ‖ ≤ M := by
  change ‖(framePhysicalScalarPullback ε t r F U (physicalMomentum ξ) : ℂ)‖ ≤ M
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hv _

theorem frameCompactScalarSymbol_commutator_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (ε : ℝ≥0) (t : ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hp : 2 * |H| ≤ (d : ℝ) / 2) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (F : (Fin 5 → ℝ) → ℝ) (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (M : ℝ≥0) (hv : ∀ v, |F v| ≤ M) (hD : ∀ v, ‖fderiv ℝ F v‖ ≤ M)
    (hs : ∀ v, v 0 < -H → F v = 0) (U : OrthogonalFrame d) :
    IsHilbertSchmidt (positionCommutator Ω (frameCompactScalarSymbol ε t r F hF hc U)) ∧
      hilbertSchmidtNorm (positionCommutator Ω (frameCompactScalarSymbol ε t r F hF hc U)) ≤
        M * Real.sqrt (scalarPullbackHeatConstant ε H) *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  have he := BoundedSymbol.operator_eq_of_symbol_eq
    (frameCompactScalarSymbol ε t r F hF hc U) volume
    (framePhysicalScalarPullbackSymbol ε t r F hF M hv U) (fun _ => rfl)
  have h := framePhysicalScalarPullbackSymbol_commutator_control Ω hfinite hpos hd ε t
    hH hp r hr F hF M hv hD hs U
  unfold positionCommutator at h ⊢
  rw [he]
  exact h

theorem envelopedRetainedScalarProduct_zero_below (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) (f g : ℝ → ℝ) (v : Fin 5 → ℝ)
    (hv : v 0 < -(u.radius : ℝ)) :
    envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) f g v = 0 := by
  simp only [envelopedRetainedScalarProduct, separatedScalarEnvelope, u.zero_below _ hv,
    zero_mul]

def retainedCoefficientC1Error (a δ R : ℝ) (z : FixedProductRetainedPowers)
    (u : CompactRadialProfile) (α θ : CompactSmoothPairProfile)
    (q w : ℝ[X]) (η : ℝ) : Prop :=
  ∀ v : Fin 5 → ℝ,
    |envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) q.eval w.eval v -
      envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ)
        (retainedNumeratorProfile a R z) (inversePowerExtension δ z.powers.j) v| ≤ η ∧
    ‖fderiv ℝ (fun v =>
      envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) q.eval w.eval v -
        envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ)
          (retainedNumeratorProfile a R z) (inversePowerExtension δ z.powers.j) v) v‖ ≤ η

theorem retainedCoefficientC1Error.mono {a δ R η ζ : ℝ}
    {z : FixedProductRetainedPowers} {u : CompactRadialProfile}
    {α θ : CompactSmoothPairProfile} {q w : ℝ[X]}
    (h : retainedCoefficientC1Error a δ R z u α θ q w η) (hηζ : η ≤ ζ) :
    retainedCoefficientC1Error a δ R z u α θ q w ζ :=
  fun v => ⟨(h v).1.trans hηζ, (h v).2.trans hηζ⟩

theorem exists_retainedSeparatedFrame_uniform_control_with_C1 {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (ε : ℝ≥0) (R : ℝ)
    (z : FixedProductRetainedPowers) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) :
    ∃ M : ℝ≥0, ∃ d₀ : ℕ, ∀ η : ℝ≥0, 0 < η → η ≤ 1 → ∃ q w : ℝ[X],
      retainedCoefficientC1Error a δ R z u α θ q w η ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, ∀ r : Point d,
      (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) → ∀ U : OrthogonalFrame d,
      let f := retainedOriginalFrameSymbol ε ha hδ t R r z u α θ U
      let g := retainedSeparatedFrameSymbol ε t r q w u α θ U
      (∀ ξ, ‖f.symbol ξ‖ ≤ M ∧ ‖g.symbol ξ‖ ≤ M ∧ ‖g.symbol ξ - f.symbol ξ‖ ≤ η) ∧
      (IsHilbertSchmidt (positionCommutator Ω f) ∧
        hilbertSchmidtNorm (positionCommutator Ω f) ≤
          M * Real.sqrt (scalarPullbackHeatConstant ε u.radius) *
            Real.sqrt (relativeHeatMass Ω hfinite)) ∧
      (IsHilbertSchmidt (positionCommutator Ω g) ∧
        hilbertSchmidtNorm (positionCommutator Ω g) ≤
          M * Real.sqrt (scalarPullbackHeatConstant ε u.radius) *
            Real.sqrt (relativeHeatMass Ω hfinite)) ∧
      (IsHilbertSchmidt (positionCommutator Ω (boundedSymbolSub g f)) ∧
        hilbertSchmidtNorm (positionCommutator Ω (boundedSymbolSub g f)) ≤
          η * Real.sqrt (scalarPullbackHeatConstant ε u.radius) *
            Real.sqrt (relativeHeatMass Ω hfinite)) := by
  let F := envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ)
    (retainedNumeratorProfile a R z) (inversePowerExtension δ z.powers.j)
  have hF : ContDiff ℝ 1 F := (contDiff_envelopedRetainedScalarProduct
    (contDiff_separatedScalarEnvelope u α θ) (contDiff_retainedNumeratorProfile ha R z)
      (contDiff_inversePowerExtension hδ z.powers.j)).of_le (by norm_num)
  have hcF : HasCompactSupport F := hasCompactSupport_envelopedRetainedScalarProduct
    (hasCompactSupport_separatedScalarEnvelope u α θ) _ _
  let M : ℝ≥0 := compactScalarC1Bound F hF hcF + 1
  obtain ⟨n, hn⟩ := exists_nat_ge (4 * (u.radius : ℝ))
  refine ⟨M, max 4 n, ?_⟩
  intro η hη hη1
  obtain ⟨q, w, hqw⟩ := exists_envelopedRetainedScalarProduct_C1_approximation
    (contDiff_separatedScalarEnvelope u α θ) (hasCompactSupport_separatedScalarEnvelope u α θ)
    (contDiff_retainedNumeratorProfile ha R z) (contDiff_inversePowerExtension hδ z.powers.j)
    (by exact_mod_cast hη)
  let G := envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) q.eval w.eval
  have hG : ContDiff ℝ 1 G := (contDiff_envelopedRetainedScalarProduct
    (contDiff_separatedScalarEnvelope u α θ) (q.contDiff_aeval ∞)
      (w.contDiff_aeval ∞)).of_le (by norm_num)
  have hcG : HasCompactSupport G := hasCompactSupport_envelopedRetainedScalarProduct
    (hasCompactSupport_separatedScalarEnvelope u α θ) _ _
  have hvF : ∀ v, |F v| ≤ M := fun v =>
    (compactScalar_value_le_C1Bound F hF hcF v).trans
      (by change _ ≤ (compactScalarC1Bound F hF hcF : ℝ) + 1; linarith)
  have hDF : ∀ v, ‖fderiv ℝ F v‖ ≤ M := fun v =>
    (compactScalar_derivative_le_C1Bound F hF hcF v).trans
      (by change _ ≤ (compactScalarC1Bound F hF hcF : ℝ) + 1; linarith)
  have hbG := compactScalar_C1_approximation_bounds F hF hcF hG
    (by exact_mod_cast hη1 : (η : ℝ) ≤ 1) (fun v => (hqw v).1) (fun v => (hqw v).2)
  let D := fun v => G v - F v
  have hD : ContDiff ℝ 1 D := hG.sub hF
  refine ⟨q, w, hqw, ?_⟩
  intro d hd Ω hfinite hpos t r hr U
  have hd4 : 4 ≤ d := (le_max_left _ _).trans hd
  have hdn : n ≤ d := (le_max_right _ _).trans hd
  have hp : 2 * |(u.radius : ℝ)| ≤ (d : ℝ) / 2 := by
    have hnd : (n : ℝ) ≤ d := by exact_mod_cast hdn
    rw [abs_of_nonneg u.radius.coe_nonneg]
    linarith only [hn, hnd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ξ
    refine ⟨frameCompactScalarSymbol_norm_le ε t r F hF hcF hvF U ξ,
      frameCompactScalarSymbol_norm_le ε t r G hG hcG (fun v => (hbG v).1) U ξ, ?_⟩
    change ‖(G _ : ℂ) - (F _ : ℂ)‖ ≤ η
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (hqw _).1
  · exact frameCompactScalarSymbol_commutator_control Ω hfinite hpos hd4 ε t
      u.radius.coe_nonneg hp r hr F hF hcF M hvF hDF
      (envelopedRetainedScalarProduct_zero_below u α θ _ _) U
  · exact frameCompactScalarSymbol_commutator_control Ω hfinite hpos hd4 ε t
      u.radius.coe_nonneg hp r hr G hG hcG M (fun v => (hbG v).1) (fun v => (hbG v).2)
      (envelopedRetainedScalarProduct_zero_below u α θ _ _) U
  · have hsD : ∀ v, v 0 < -(u.radius : ℝ) → D v = 0 := by
      intro v hv
      dsimp only [D, G, F]
      rw [
        envelopedRetainedScalarProduct_zero_below u α θ _ _ v hv,
        envelopedRetainedScalarProduct_zero_below u α θ _ _ v hv, sub_self]
    have h := framePhysicalScalarPullbackSymbol_commutator_control Ω hfinite hpos hd4 ε t
      u.radius.coe_nonneg hp r hr D hD η (fun v => (hqw v).1) (fun v => (hqw v).2) hsD U
    have he := BoundedSymbol.operator_eq_of_symbol_eq
      (boundedSymbolSub (retainedSeparatedFrameSymbol ε t r q w u α θ U)
        (retainedOriginalFrameSymbol ε ha hδ t R r z u α θ U)) volume
      (framePhysicalScalarPullbackSymbol ε t r D hD η (fun v => (hqw v).1) U)
      (fun _ => (Complex.ofReal_sub _ _).symm)
    unfold positionCommutator at h ⊢
    rw [he]
    exact h

theorem exists_retainedSeparatedFrame_uniform_control {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (ε : ℝ≥0) (R : ℝ)
    (z : FixedProductRetainedPowers) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) :
    ∃ M : ℝ≥0, ∃ d₀ : ℕ, ∀ η : ℝ≥0, 0 < η → η ≤ 1 → ∃ q w : ℝ[X],
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, ∀ r : Point d,
      (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) → ∀ U : OrthogonalFrame d,
      let f := retainedOriginalFrameSymbol ε ha hδ t R r z u α θ U
      let g := retainedSeparatedFrameSymbol ε t r q w u α θ U
      (∀ ξ, ‖f.symbol ξ‖ ≤ M ∧ ‖g.symbol ξ‖ ≤ M ∧ ‖g.symbol ξ - f.symbol ξ‖ ≤ η) ∧
      (IsHilbertSchmidt (positionCommutator Ω f) ∧
        hilbertSchmidtNorm (positionCommutator Ω f) ≤
          M * Real.sqrt (scalarPullbackHeatConstant ε u.radius) *
            Real.sqrt (relativeHeatMass Ω hfinite)) ∧
      (IsHilbertSchmidt (positionCommutator Ω g) ∧
        hilbertSchmidtNorm (positionCommutator Ω g) ≤
          M * Real.sqrt (scalarPullbackHeatConstant ε u.radius) *
            Real.sqrt (relativeHeatMass Ω hfinite)) ∧
      (IsHilbertSchmidt (positionCommutator Ω (boundedSymbolSub g f)) ∧
        hilbertSchmidtNorm (positionCommutator Ω (boundedSymbolSub g f)) ≤
          η * Real.sqrt (scalarPullbackHeatConstant ε u.radius) *
            Real.sqrt (relativeHeatMass Ω hfinite)) := by
  obtain ⟨M, D, h⟩ := exists_retainedSeparatedFrame_uniform_control_with_C1 ha hδ ε R z u α θ
  refine ⟨M, D, ?_⟩
  intro η hη hη1
  obtain ⟨q, w, _, hb⟩ := h η hη hη1
  exact ⟨q, w, hb⟩

end HighDimensionalNeumannPolya
