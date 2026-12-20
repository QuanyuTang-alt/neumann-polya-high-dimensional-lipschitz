module

public import HighDimensionalNeumannPolya.FrameCompactScalarSymbols
public import HighDimensionalNeumannPolya.SourceFrameCoefficientReplacement

/-!
Actual replacement of an original retained coefficient by one finite
separated polynomial collection. The error is at most eta K B for
all physical parameters, dimensions, domains and frames. The constant
and dimensional threshold precede eta and the approximation polynomials.
The radial support band is distinct from the scalar parameter t.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial ContDiff InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def retainedCoefficientAnchor (u : CompactRadialProfile)
    (k : RadialKernelKind) (as : List SourceFrameCompactLetter) : SourceFrameCompactLetter :=
  ⟨SmoothAngularRadialWeight.ofRadial
    (radialEndpointCutoff (u :: sourceFrameCompactProfiles as)), k⟩

variable {d : ℕ}

theorem retainedOriginalFrameSymbol_anchor (ε : ℝ≥0) {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (t R : ℝ) (r : Point d)
    (z : FixedProductRetainedPowers) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) (k : RadialKernelKind)
    (as : List SourceFrameCompactLetter) (U : OrthogonalFrame d) (ξ : Point d) :
    (retainedOriginalFrameSymbol ε ha hδ t R r z u α θ U).symbol ξ *
      ((retainedCoefficientAnchor u k as).weight.symbol ε r 0 U).symbol ξ =
        (retainedOriginalFrameSymbol ε ha hδ t R r z u α θ U).symbol ξ := by
  change _ * (((radialEndpointCutoff (u :: sourceFrameCompactProfiles as)).symbol 0).symbol ξ *
    (1 : ℂ)) = _
  rw [mul_one]
  exact frameCompactScalarSymbol_radialEndpointCutoff ε t r u α θ _ _ _ _
    (u :: sourceFrameCompactProfiles as) List.mem_cons_self U ξ

theorem retainedSeparatedFrameSymbol_anchor (ε : ℝ≥0) (t : ℝ) (r : Point d)
    (q w : ℝ[X]) (u : CompactRadialProfile) (α θ : CompactSmoothPairProfile)
    (k : RadialKernelKind) (as : List SourceFrameCompactLetter)
    (U : OrthogonalFrame d) (ξ : Point d) :
    (retainedSeparatedFrameSymbol ε t r q w u α θ U).symbol ξ *
      ((retainedCoefficientAnchor u k as).weight.symbol ε r 0 U).symbol ξ =
        (retainedSeparatedFrameSymbol ε t r q w u α θ U).symbol ξ := by
  change _ * (((radialEndpointCutoff (u :: sourceFrameCompactProfiles as)).symbol 0).symbol ξ *
    (1 : ℂ)) = _
  rw [mul_one]
  exact frameCompactScalarSymbol_radialEndpointCutoff ε t r u α θ _ _ _ _
    (u :: sourceFrameCompactProfiles as) List.mem_cons_self U ξ

set_option maxHeartbeats 800000 in
theorem retainedCoefficient_relativeTrace_approximation {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (ε : ℝ≥0) (R : ℝ)
    (z : FixedProductRetainedPowers) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) (τ : ℝ≥0) (hτ : 0 < τ)
    (k : RadialKernelKind) (b : SourceFrameCompactLetter) (bs : List SourceFrameCompactLetter) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ η : ℝ≥0, 0 < η → ∃ q w : ℝ[X],
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, δ ≤ t → ∀ r : Point d,
      (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) → ∀ U : OrthogonalFrame d,
      ‖sourceFrameCoefficientRelativeTrace Ω 0 τ hτ ε r
          (retainedCoefficientAnchor u k (b :: bs))
          (retainedSeparatedFrameSymbol ε t r q w u α θ U) (b :: bs) U -
        sourceFrameCoefficientRelativeTrace Ω 0 τ hτ ε r
          (retainedCoefficientAnchor u k (b :: bs))
          (retainedOriginalFrameSymbol ε ha hδ t R r z u α θ U) (b :: bs) U‖ ≤
            η * K * relativeHeatMass Ω hfinite := by
  let A := retainedCoefficientAnchor u k (b :: bs)
  let T := sourceFrameAngularFreezingShell 0 (A :: b :: bs)
  let C : ℝ≥0 := ⟨Real.sqrt (scalarPullbackHeatConstant ε u.radius), Real.sqrt_nonneg _⟩
  obtain ⟨K, hK, hbound⟩ := smallMultiplier_sourceFrameTrace_constant ε T C τ hτ A b bs
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (4 * (u.radius : ℝ))
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (4 * T)
  refine ⟨K, hK, max 4 (max n₀ n₁), ?_⟩
  intro η hη
  obtain ⟨q, w, happrox⟩ := exists_envelopedRetainedScalarProduct_C1_approximation
    (contDiff_separatedScalarEnvelope u α θ) (hasCompactSupport_separatedScalarEnvelope u α θ)
      (contDiff_retainedNumeratorProfile ha R z)
      (contDiff_inversePowerExtension hδ z.powers.j) (by exact_mod_cast hη)
  let F : (Fin 5 → ℝ) → ℝ := fun v =>
    envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) q.eval w.eval v -
      envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ)
        (retainedNumeratorProfile a R z) (inversePowerExtension δ z.powers.j) v
  have hF : ContDiff ℝ 1 F := ((contDiff_envelopedRetainedScalarProduct
    (contDiff_separatedScalarEnvelope u α θ) (q.contDiff_aeval ∞) (w.contDiff_aeval ∞)).sub
      (contDiff_envelopedRetainedScalarProduct (contDiff_separatedScalarEnvelope u α θ)
        (contDiff_retainedNumeratorProfile ha R z)
        (contDiff_inversePowerExtension hδ z.powers.j))).of_le (by norm_num)
  have hv : ∀ v, |F v| ≤ η := fun v => (happrox v).1
  have hD : ∀ v, ‖fderiv ℝ F v‖ ≤ η := fun v => (happrox v).2
  have hs : ∀ v, v 0 < -(u.radius : ℝ) → F v = 0 := by
    intro v h
    simp only [F, envelopedRetainedScalarProduct, separatedScalarEnvelope,
      u.zero_below _ h, zero_mul, sub_self]
  refine ⟨q, w, ?_⟩
  intro d hd Ω hfinite hpos t _ r hr U
  let m := boundedSymbolSub (retainedSeparatedFrameSymbol ε t r q w u α θ U)
    (retainedOriginalFrameSymbol ε ha hδ t R r z u α θ U)
  let small := framePhysicalScalarPullbackSymbol ε t r F hF η hv U
  have heSymbol (ξ : Point d) : m.symbol ξ = small.symbol ξ := by
    change ((envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) q.eval w.eval
      (physicalScalarCoordinates ε ((d : ℝ) / 2) t r
        (frameIsometry U (physicalMomentum ξ))) : ℝ) : ℂ) -
      ((envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ)
        (retainedNumeratorProfile a R z) (inversePowerExtension δ z.powers.j)
          (physicalScalarCoordinates ε ((d : ℝ) / 2) t r
            (frameIsometry U (physicalMomentum ξ))) : ℝ) : ℂ) = _
    exact (Complex.ofReal_sub _ _).symm
  have heOp : m.operator volume = small.operator volume :=
    BoundedSymbol.operator_eq_of_symbol_eq m volume small heSymbol
  have heComm : positionCommutator Ω m = positionCommutator Ω small := by
    unfold positionCommutator
    rw [heOp]
  have hd4 : 4 ≤ d := (le_max_left _ _).trans hd
  have hd₀ : n₀ ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hd₁ : n₁ ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
  have hp₀ : 2 * |(u.radius : ℝ)| ≤ (d : ℝ) / 2 := by
    have hnd : (n₀ : ℝ) ≤ d := by exact_mod_cast hd₀
    rw [abs_of_nonneg u.radius.coe_nonneg]
    linarith only [hn₀, hnd]
  have hcomm := framePhysicalScalarPullbackSymbol_commutator_control Ω hfinite hpos hd4 ε t
    u.radius.coe_nonneg hp₀ r hr F hF η hv hD hs U
  have hmc : IsHilbertSchmidt (positionCommutator Ω m) := by rw [heComm]; exact hcomm.1
  have hcnm : hilbertSchmidtNorm (positionCommutator Ω m) ≤
      η * C * Real.sqrt (relativeHeatMass Ω hfinite) := by rw [heComm]; exact hcomm.2
  have hsmall : ∀ ξ, ‖m.symbol ξ‖ ≤ η := fun ξ => by rw [heSymbol]; exact small.norm_le ξ
  have hT : 0 ≤ T := sourceFrameAngularFreezingShell_nonneg (by norm_num) _
  have hpT : 2 * |T| ≤ (d : ℝ) / 2 := by
    have hnd : (n₁ : ℝ) ≤ d := by exact_mod_cast hd₁
    rw [abs_of_nonneg hT]
    linarith only [hn₁, hnd]
  have hencl := sourceFrameAngularFreezingShell_enclosed
    (v := 0) (V := 0) (by norm_num : |(0 : ℝ)| ≤ 0) (A :: b :: bs)
  have h := hbound d Ω hfinite hpos hd4 r hr η (by exact_mod_cast hη) m hsmall hmc hcnm
    0 T hencl.1 hencl.2 hT le_rfl hpT U
  rw [sourceFrameCoefficientRelativeTrace_sub Ω hfinite 0 hτ ε r A b bs
    (retainedSeparatedFrameSymbol ε t r q w u α θ U)
    (retainedOriginalFrameSymbol ε ha hδ t R r z u α θ U) U
    (retainedSeparatedFrameSymbol_anchor ε t r q w u α θ k (b :: bs) U)
    (retainedOriginalFrameSymbol_anchor ε ha hδ t R r z u α θ k (b :: bs) U)]
  exact h

end HighDimensionalNeumannPolya
