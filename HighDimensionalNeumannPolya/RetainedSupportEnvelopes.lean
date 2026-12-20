module

public import HighDimensionalNeumannPolya.RetainedFrameWordHaarApproximation
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
Dimension-free compact envelopes for the literal retained coefficient.
The angular envelope includes the original g truncation, namely the
complement of the high-g mark at parameter 2 G. No truncation is removed
by inserting these envelopes.
-/

@[expose] public noncomputable section

open Set
open scoped InnerProductSpace NNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def retainedGBump (G : ℝ) (g : ℝ) : ℝ :=
  1 - Real.smoothTransition (g - G)

theorem retainedGBump_zero {G g : ℝ} (hg : G + 1 ≤ g) :
    retainedGBump G g = 0 := by
  rw [retainedGBump, Real.smoothTransition.one_of_one_le
    (by linarith only [hg]), sub_self]

theorem retainedGBump_one {G g : ℝ} (hg : g ≤ G) :
    retainedGBump G g = 1 := by
  rw [retainedGBump, Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr hg), sub_zero]

def retainedPairBump (R : ℝ≥0) : ContDiffBump (0 : ℝ × ℝ) where
  rIn := R + 1
  rOut := R + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

def retainedPairEnvelope (R : ℝ≥0) : CompactSmoothPairProfile where
  profile := retainedPairBump R
  smooth := (retainedPairBump R).contDiff
  compact := (retainedPairBump R).hasCompactSupport

theorem retainedPairEnvelope_one (R : ℝ≥0) (z : ℝ × ℝ) (hz : ‖z‖ ≤ R) :
    (retainedPairEnvelope R).profile z = 1 := by
  apply (retainedPairBump R).one_of_mem_closedBall
  change dist z 0 ≤ (R : ℝ) + 1
  rw [dist_zero_right]
  linarith only [hz]

def retainedRadialEnvelopeRadius (R T G : ℝ) : ℝ≥0 :=
  ⟨|R| + |T| + |G| + 3, by positivity⟩

def retainedRadialEnvelope (R T G : ℝ) : CompactRadialProfile where
  profile := radialEndpointBump (retainedRadialEnvelopeRadius R T G)
  smooth := (radialEndpointBump _).contDiff
  compact := (radialEndpointBump _).hasCompactSupport

def retainedAngularEnvelopeRadius (G : ℝ) : ℝ≥0 := ⟨|G| + 2, by positivity⟩

def retainedAngularEnvelope (G : ℝ) : CompactSmoothPairProfile where
  profile z := (retainedPairEnvelope (retainedAngularEnvelopeRadius G)).profile z *
    retainedGBump G z.1
  smooth := (retainedPairEnvelope _).smooth.mul
    (contDiff_const.sub ((Real.smoothTransition.contDiff (n := ⊤)).comp
      (contDiff_fst.sub contDiff_const)))
  compact := (retainedPairEnvelope _).compact.mul_right

def retainedParameterEnvelopeRadius (ε : ℝ≥0) (T : ℝ) : ℝ≥0 :=
  ⟨|T| + 4 * (ε : ℝ) ^ 2 + 1, by positivity⟩

def retainedParameterEnvelope (ε : ℝ≥0) (T : ℝ) : CompactSmoothPairProfile :=
  retainedPairEnvelope (retainedParameterEnvelopeRadius ε T)

theorem retained_envelopes_on_scalar_box (ε : ℝ≥0) {R T G : ℝ}
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hG : 0 ≤ G) (v : Fin 5 → ℝ)
    (hx : 0 ≤ v 0 + v 1 + v 3) (hxR : v 0 + v 1 + v 3 ≤ R + 1)
    (hg : 0 ≤ v 1) (hgG : v 1 ≤ G + 1) (hℓ : |v 2| ≤ v 1 / 20)
    (ht : 0 ≤ v 3) (htT : v 3 ≤ T)
    (hβ : 0 ≤ v 4) (hβε : v 4 ≤ 4 * (ε : ℝ) ^ 2) :
    separatedScalarEnvelope (retainedRadialEnvelope R T G)
      (retainedAngularEnvelope G) (retainedParameterEnvelope ε T) v =
        retainedGBump G (v 1) := by
  have hs : ‖v 0‖ ≤ retainedRadialEnvelopeRadius R T G := by
    rw [Real.norm_eq_abs, abs_le]
    change -(|R| + |T| + |G| + 3) ≤ v 0 ∧
      v 0 ≤ |R| + |T| + |G| + 3
    rw [abs_of_nonneg hR, abs_of_nonneg hT, abs_of_nonneg hG]
    constructor <;> linarith only [hx, hxR, hg, hgG, ht, htT, hR, hT, hG]
  have hu : (retainedRadialEnvelope R T G).profile (v 0) = 1 := by
    apply (radialEndpointBump _).one_of_mem_closedBall
    change dist (v 0) 0 ≤ (retainedRadialEnvelopeRadius R T G : ℝ) + 1
    rw [dist_zero_right]
    linarith only [hs]
  have ha : ‖(v 1, v 2)‖ ≤ retainedAngularEnvelopeRadius G := by
    rw [Prod.norm_def]
    apply max_le
    · rw [Real.norm_eq_abs, abs_of_nonneg hg]
      change v 1 ≤ |G| + 2
      rw [abs_of_nonneg hG]
      linarith only [hgG]
    · rw [Real.norm_eq_abs]
      change |v 2| ≤ |G| + 2
      rw [abs_of_nonneg hG]
      linarith only [hℓ, hgG, hG]
  have hθ : ‖(v 3, v 4)‖ ≤ retainedParameterEnvelopeRadius ε T := by
    rw [Prod.norm_def]
    apply max_le
    · rw [Real.norm_eq_abs, abs_of_nonneg ht]
      change v 3 ≤ |T| + 4 * (ε : ℝ) ^ 2 + 1
      exact htT.trans (by have := sq_nonneg (ε : ℝ); linarith only [le_abs_self T, this])
    · rw [Real.norm_eq_abs, abs_of_nonneg hβ]
      change v 4 ≤ |T| + 4 * (ε : ℝ) ^ 2 + 1
      linarith only [hβε, abs_nonneg T]
  unfold separatedScalarEnvelope retainedAngularEnvelope retainedParameterEnvelope
  dsimp only
  rw [hu, retainedPairEnvelope_one _ _ ha, retainedPairEnvelope_one _ _ hθ,
    one_mul, one_mul, mul_one]

variable {d : ℕ}

def physicalRetainedGProduct (ε : ℝ≥0) (a t l : ℝ) (r : Point d)
    (R G : ℝ) (z : FixedProductRetainedPowers) (y : Point d) : ℝ :=
  physicalFixedRetainedProduct ε a t l r R z y *
    retainedGBump G (physicalRegularization ε y)

theorem physicalRetainedGProduct_removed (ε : ℝ≥0) (a t l : ℝ) (r : Point d)
    (R G : ℝ) (z : FixedProductRetainedPowers) :
    (fun y => physicalFixedRetainedProduct ε a t l r R z y -
      physicalRetainedGProduct ε a t l r R G z y) =
        physicalHighGCutoff ε (2 * G) (physicalFixedRetainedProduct ε a t l r R z) := by
  funext y
  simp only [physicalRetainedGProduct, retainedGBump, physicalHighGCutoff,
    physicalHighMark, show 2 * G / 2 = G by ring]
  ring

theorem physicalFixedRetainedProduct_zero_above (ε : ℝ≥0) (a t l : ℝ)
    (r y : Point d) (R : ℝ) (z : FixedProductRetainedPowers) (hq : 0 < z.q)
    (hx : R + 1 ≤ physicalXSymbol ε ((d : ℝ) / 2) t y) :
    physicalFixedRetainedProduct ε a t l r R z y = 0 := by
  obtain ⟨q, hq'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z.q ≠ 0)
  unfold physicalFixedRetainedProduct
  rw [hq', physicalLowXPower_eq_cutoff_mul, physicalLowXCutoff_zero ε t R _ y hx,
    zero_mul]

theorem physicalRetainedGProduct_eq_enveloped (ε : ℝ≥0) {a : ℝ}
    (ha : 0 < a) {R T G t : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) (hG : 0 ≤ G)
    (ht : 0 ≤ t) (htT : t ≤ T) (l : ℝ) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : FixedProductRetainedPowers) (hq : 0 < z.q) (y : Point d) :
    separatedScalarEnvelope (retainedRadialEnvelope R T G)
      (retainedAngularEnvelope G) (retainedParameterEnvelope ε T)
        (physicalScalarCoordinates ε ((d : ℝ) / 2) t r y) *
      physicalFixedRetainedProduct ε a t l r R z y =
        physicalRetainedGProduct ε a t l r R G z y := by
  by_cases hf : physicalFixedRetainedProduct ε a t l r R z y = 0
  · rw [hf, mul_zero, physicalRetainedGProduct, hf, zero_mul]
  by_cases hg : G + 1 ≤ physicalRegularization ε y
  · have hb := retainedGBump_zero hg
    change (_ * (_ * retainedGBump G (physicalRegularization ε y)) * _) * _ = _
    simp only [hb, mul_zero, zero_mul, physicalRetainedGProduct]
  have hx : 0 ≤ physicalXSymbol ε ((d : ℝ) / 2) t y := by
    by_contra hn
    exact hf (physicalFixedRetainedProduct_supported ε ha t l r R z y (lt_of_not_ge hn))
  have hxR : physicalXSymbol ε ((d : ℝ) / 2) t y ≤ R + 1 := by
    by_contra hn
    exact hf (physicalFixedRetainedProduct_zero_above ε a t l r y R z hq (le_of_not_ge hn))
  have hgn : 0 ≤ physicalRegularization ε y :=
    regularization_nonneg ε (momentumToFrequency y)
  have hℓ := modulation_inner_le_regularization ε r (momentumToFrequency y) hr
  rw [physicalMomentum_momentumToFrequency] at hℓ
  have hnr := norm_translation_le ε r hr
  have hβ : ‖r‖ ^ 2 ≤ 4 * (ε : ℝ) ^ 2 := by
    nlinarith only [hnr, norm_nonneg r, ε.coe_nonneg]
  have he := retained_envelopes_on_scalar_box ε hR hT hG
    (physicalScalarCoordinates ε ((d : ℝ) / 2) t r y)
    (by change 0 ≤ (d : ℝ) / 2 - ‖y‖ ^ 2 + physicalRegularization ε y + t
        unfold physicalXSymbol at hx
        linarith only [hx])
    (by change (d : ℝ) / 2 - ‖y‖ ^ 2 + physicalRegularization ε y + t ≤ R + 1
        unfold physicalXSymbol at hxR
        linarith only [hxR])
    hgn (lt_of_not_ge hg).le hℓ ht htT (sq_nonneg ‖r‖) hβ
  rw [he]
  exact mul_comm _ _

theorem retainedOriginalFrameSymbol_eq_physicalG (ε : ℝ≥0) {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) {R T G t : ℝ}
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hG : 0 ≤ G)
    (hδt : δ ≤ t) (htT : t ≤ T)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : FixedProductRetainedPowers) (hq : 0 < z.q)
    (U : OrthogonalFrame d) (ξ : Point d) :
    (retainedOriginalFrameSymbol ε ha hδ t R r z
      (retainedRadialEnvelope R T G) (retainedAngularEnvelope G)
        (retainedParameterEnvelope ε T) U).symbol ξ =
      (physicalRetainedGProduct ε a t 0 r R G z
        (frameIsometry U (physicalMomentum ξ)) : ℂ) := by
  rw [retainedOriginalFrameSymbol_eq_physical ε ha hδ hδt R r hr]
  exact congrArg Complex.ofReal (physicalRetainedGProduct_eq_enveloped ε ha
    hR hT hG (hδ.le.trans hδt) htT 0 r hr z hq _)

theorem uniform_retainedOriginalFrameSymbol_eq_penalizedG {R : ℝ} (hR : 0 ≤ R) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ≥0, ∀ a δ : ℝ,
      ∀ ha : 0 < a, ∀ hδ : 0 < δ, ∀ T G : ℝ, 0 ≤ T → 0 ≤ G →
        ∀ t : ℝ, δ ≤ t → t ≤ T → ∀ l : ℝ, ∀ r : Point d,
          (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
          ∀ z : FixedProductRetainedPowers, 0 < z.q →
          ∀ U : OrthogonalFrame d, ∀ ξ : Point d,
            (retainedOriginalFrameSymbol ε ha hδ t R r z
              (retainedRadialEnvelope R T G) (retainedAngularEnvelope G)
                (retainedParameterEnvelope ε T) U).symbol ξ =
              (physicalRetainedGProduct ε a t l r R G z
                (frameIsometry U (physicalMomentum ξ)) : ℂ) := by
  obtain ⟨d₀, hd₀⟩ := uniform_fixedRetainedPenaltyRemoval hR
  refine ⟨d₀, ?_⟩
  intro d hd ε a δ ha hδ T G hT hG t hδt htT l r hr z hq U ξ
  rw [retainedOriginalFrameSymbol_eq_physicalG ε ha hδ hR hT hG hδt htT r hr z hq]
  unfold physicalRetainedGProduct
  rw [hd₀ d hd ε t (hδ.le.trans hδt) a l r z hq]

end HighDimensionalNeumannPolya
