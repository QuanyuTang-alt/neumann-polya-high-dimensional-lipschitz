module

public import HighDimensionalNeumannPolya.SelectedLayerExponential

/-!
Finite paths with explicit source factors and their layer indices.
Every value bound used by the open-path reduction follows from the
actual smooth layer, rather than being a separate operator premise.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def SupportedComplexSourceFactor.layer {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d) (n : ℕ) :
    SupportedComplexSourceFactor ε t d :=
  ⟨a.factor.layer n, a.factor.layer_sourceSupported a.source n⟩

inductive SourceLayerPathFactor (ε : ℝ≥0) (t : ℝ) (d : ℕ)
  | multiplier (a : SupportedComplexSourceFactor ε t d) (n : ℕ)
  | projection

def SourceLayerPathFactor.path {ε : ℝ≥0} {t : ℝ} (hd : 2 ≤ d) :
    SourceLayerPathFactor ε t d → SourceProjectionPathFactor ε t d
  | .multiplier a n => .multiplier (SourceProjectionFactor.layer hd a n 0)
  | .projection => .projection

def SourceLayerPathFactor.bounded {ε : ℝ≥0} {t : ℝ} (C : ℝ) (N M : ℕ) :
    SourceLayerPathFactor ε t d → Prop
  | .multiplier a n => a.factor.bound ≤ C ∧ a.factor.degree ≤ N ∧ n ≤ M
  | .projection => True

def sourceLayerPath {ε : ℝ≥0} {t : ℝ} (hd : 2 ≤ d)
    (us : List (SourceLayerPathFactor ε t d)) :
    List (SourceProjectionPathFactor ε t d) :=
  us.map (SourceLayerPathFactor.path hd)

def sourceLayerControlBound (ε : ℝ≥0) (C : ℝ) : ℝ :=
  1 + C + 2 * C * sourceLayerConstant ε

theorem sourceLayerControlBound_ge_one (ε : ℝ≥0) {C : ℝ} (hC : 0 ≤ C) :
    1 ≤ sourceLayerControlBound ε C := by
  unfold sourceLayerControlBound
  have h := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC)
    (sourceLayerConstant_nonneg ε)
  linarith

theorem sourceLayerControlBound_ge (ε : ℝ≥0) {C : ℝ} (hC : 0 ≤ C) :
    C ≤ sourceLayerControlBound ε C := by
  unfold sourceLayerControlBound
  have h := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC)
    (sourceLayerConstant_nonneg ε)
  linarith

theorem source_layer_control_bound {ε : ℝ≥0} {t C : ℝ}
    (hC : 0 ≤ C) (a : SupportedComplexSourceFactor ε t d)
    (ha : a.factor.bound ≤ C) (n : ℕ) :
    (a.layer n).factor.bound ≤ sourceLayerControlBound ε C := by
  change 2 * a.factor.bound * sourceLayerConstant ε ≤ _
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 2)) (sourceLayerConstant_nonneg ε)
  unfold sourceLayerControlBound
  linarith

theorem sourceLayerPath_source_bounds {ε : ℝ≥0} {t C : ℝ}
    (hC : 0 ≤ C) (N M : ℕ) (hd : 2 ≤ d)
    (us : List (SourceLayerPathFactor ε t d))
    (hu : ∀ u ∈ us, u.bounded C N M) :
    ∀ a ∈ sourcePathSources (sourceLayerPath hd us),
      a.factor.bound ≤ sourceLayerControlBound ε C := by
  induction us with
  | nil => simp only [sourceLayerPath, List.map_nil, sourcePathSources, List.filterMap_nil,
      List.not_mem_nil, false_implies, implies_true]
  | cons u us ih =>
    have hut := fun v hv => hu v (List.mem_cons_of_mem u hv)
    cases u with
    | multiplier a n =>
      intro b hb
      change b ∈ a.layer n :: sourcePathSources (sourceLayerPath hd us) at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact source_layer_control_bound hC a (hu _ List.mem_cons_self).1 n
      · exact ih hut b hb
    | projection =>
      intro b hb
      change b ∈ sourcePathSources (sourceLayerPath hd us) at hb
      exact ih hut b hb

theorem sourceLayerPath_value_bounds {ε : ℝ≥0} {t C : ℝ}
    (hC : 0 ≤ C) (N M : ℕ) (hd : 2 ≤ d)
    (us : List (SourceLayerPathFactor ε t d))
    (hu : ∀ u ∈ us, u.bounded C N M) :
    ∀ u ∈ sourcePathLetters (sourceLayerPath hd us),
      ProjectionPathValueBound
        (1 + sourceLayerControlBound ε C * ((M : ℝ) + 3) ^ N) u := by
  intro u hu'
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu'
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  cases w with
  | projection => trivial
  | multiplier a n =>
    obtain ⟨ha, hdegree, hn⟩ := hu _ hw
    change a.factor.bound * ((n : ℝ) + 3) ^ a.factor.degree ≤ _
    have hn' : (n : ℝ) ≤ M := by exact_mod_cast hn
    have hpow : ((n : ℝ) + 3) ^ a.factor.degree ≤ ((M : ℝ) + 3) ^ N :=
      (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
        (pow_le_pow_right₀ (by have h := Nat.cast_nonneg (α := ℝ) M; linarith) hdegree)
    have hbound := mul_le_mul (ha.trans (sourceLayerControlBound_ge ε hC)) hpow
      (pow_nonneg (by positivity) _) (zero_le_one.trans (sourceLayerControlBound_ge_one ε hC))
    linarith

def sourceMiddleRightDefect {ε : ℝ≥0} {t : ℝ}
    (Ω : Opens (Point d)) (a : SupportedComplexSourceFactor ε t d)
    (before after : List (SourceProjectionPathFactor ε t d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  projectionPathWord (positionProjection Ω) (sourcePathLetters before).reverse *
      a.symbol.operator volume * projectionPathWord (positionProjection Ω) (sourcePathLetters after) -
    (projectionPathFreeProduct (sourcePathLetters before).reverse * a.symbol.operator volume *
      projectionPathFreeProduct (sourcePathLetters after)) * positionProjection Ω

theorem uniform_source_layer_middle_exponential (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (N L : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∃ h₀ : 2 ≤ d₀,
      ∀ d : ℕ, ∀ hd : d₀ ≤ d,
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
            ∀ a : SupportedComplexSourceFactor ε t d, a.factor.bound ≤ C →
              ∀ n M j : ℕ, ∀ before after : List (SourceLayerPathFactor ε t d),
                before.length ≤ L → after.length ≤ L →
                  (∀ u ∈ before, u.bounded C N M) →
                    (∀ u ∈ after, u.bounded C N M) →
                      let bs := sourceLayerPath (h₀.trans hd) before
                      let cs := sourceLayerPath (h₀.trans hd) after
                      (a.layer n).factor.degree +
                        complexSourceWordDegree ((sourcePathSources bs).map
                          SupportedComplexSourceFactor.factor) +
                        complexSourceWordDegree ((sourcePathSources cs).map
                          SupportedComplexSourceFactor.factor) ≤ N →
                        (projectionPathHasProjection (sourcePathLetters bs) = true ∨
                          projectionPathHasProjection (sourcePathLetters cs) = true) →
                          ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                            ((n = M ∧ j ≤ M) ∨ (M ≤ j ∧ j ≤ s.card)) →
                              IsHilbertSchmidt (sourceMiddleRightDefect Ω (a.layer n) bs cs) ∧
                                hilbertSchmidtNorm (sourceMiddleRightDefect Ω (a.layer n) bs cs) ≤
                                  K * Real.exp (-sourceLayerWordRate ε *
                                    ((M : ℝ) + (j : ℝ))) *
                                      Real.sqrt (sourceProjectionHeatBudget Ω hfinite) := by
  obtain ⟨K, D, hD⟩ := uniform_source_middle_projection_paths ε hT N
  obtain ⟨Q, hQ, hQbound⟩ := selectedLayer_polynomial_gain ε K
    (sourceMiddlePolynomialBudget_polynomial (sourceLayerControlBound ε C) N L)
  refine ⟨Q, hQ, max D 2, le_max_right _ _, ?_⟩
  intro d hd Ω hfinite hpos t ht htT a ha n M j before after hbefore hafter hb hc
  dsimp only
  intro hN hp s hs hselect
  let hd₂ : 2 ≤ d := (le_max_right D 2).trans hd
  let bs := sourceLayerPath hd₂ before
  let cs := sourceLayerPath hd₂ after
  have h := (hD d ((le_max_left D 2).trans hd) Ω hfinite hpos t ht htT
    (a.layer n) bs cs hN s (hs.layerPiece n) ((n : ℝ) - 1)
      (a.factor.layer_lowerSupported a.source n)).rightProjection hp
  dsimp only at h
  change IsHilbertSchmidt (sourceMiddleRightDefect Ω (a.layer n) bs cs) ∧
    hilbertSchmidtNorm (sourceMiddleRightDefect Ω (a.layer n) bs cs) ≤ _ at h
  refine ⟨h.1, h.2.trans ?_⟩
  let C' := sourceLayerControlBound ε C
  let R := 1 + C' * ((M : ℝ) + 3) ^ N
  have hC' : 1 ≤ C' := sourceLayerControlBound_ge_one ε hC
  have hR : 1 ≤ R := by
    dsimp only [R]
    have h := mul_nonneg (zero_le_one.trans hC')
      (pow_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ) + 3) N)
    linarith
  have hbudget := sourceMiddlePathBudget_le hC' hR L (a.layer n)
    (source_layer_control_bound hC a ha n) bs cs
    (by simpa only [bs, sourceLayerPath, List.length_map] using hbefore)
    (by simpa only [cs, sourceLayerPath, List.length_map] using hafter)
    (sourceLayerPath_source_bounds hC N M hd₂ before hb)
    (sourceLayerPath_source_bounds hC N M hd₂ after hc)
    (sourceLayerPath_value_bounds hC N M hd₂ before hb)
    (sourceLayerPath_value_bounds hC N M hd₂ after hc)
  dsimp only at hbudget
  change _ ≤ sourceMiddlePolynomialBudget C' N L (M : ℝ) at hbudget
  have hnorm : |sourceMiddlePolynomialBudget C' N L (M : ℝ)| =
      sourceMiddlePolynomialBudget C' N L (M : ℝ) :=
    abs_of_nonneg (sourceMiddlePolynomialBudget_nonneg hC' (Nat.cast_nonneg M) N L)
  have hgain := hQbound n M j s.card hselect
  rw [hnorm] at hgain
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hbudget (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hgain (Real.sqrt_nonneg _))

end HighDimensionalNeumannPolya
