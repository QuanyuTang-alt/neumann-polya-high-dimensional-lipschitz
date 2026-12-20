module

public import HighDimensionalNeumannPolya.SourceCutoffLayerExponential
public import HighDimensionalNeumannPolya.SourcePositionFiniteReconstruction

/-!
Full finite reconstruction of the actual cutoff displacement and
gradient. The bounds are independent of the finite layer cutoff.
Trace interchange is justified by actual trace class of every summand.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem traceNorm_finset_sum_le {H K ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace H] [CompleteSpace K]
    (s : Finset ι) (A : ι → H →L[ℂ] K) (hc : ∀ i ∈ s, IsTraceClass (A i)) :
    IsTraceClass (∑ i ∈ s, A i) ∧
      traceNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, traceNorm (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, traceNorm_zero]
    exact ⟨isTraceClass_zero, le_rfl⟩
  | @insert i s hi ih =>
    have ht := ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
    have hh := hc i (Finset.mem_insert_self i s)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨hh.add ht.1, (traceNorm_add_le hh ht.1).trans (add_le_add le_rfl ht.2)⟩

theorem traceNorm_layer_cube_sum_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c Q B : ℝ} (hc : 0 < c) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (k K j : ℕ) (A : (Fin k → Fin (K + 1)) → H →L[ℂ] H)
    (hA : ∀ ns, IsTraceClass (A ns) ∧
      traceNorm (A ns) ≤ Q * Real.exp (-c * ((layerTupleMaximum ns : ℝ) + j)) * B) :
    IsTraceClass (∑ ns, A ns) ∧ traceNorm (∑ ns, A ns) ≤
      Q * finiteLayerCubeBudget c k * Real.exp (-c * (j : ℝ)) * B := by
  have hs := traceNorm_finset_sum_le Finset.univ A (fun ns _ => (hA ns).1)
  refine ⟨hs.1, hs.2.trans ?_⟩
  apply (Finset.sum_le_sum (fun ns _ => (hA ns).2)).trans
  calc
    (∑ ns : Fin k → Fin (K + 1),
      Q * Real.exp (-c * ((layerTupleMaximum ns : ℝ) + j)) * B) =
        (Q * B) * ∑ ns : Fin k → Fin (K + 1),
          Real.exp (-c * ((layerTupleMaximum ns : ℝ) + j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ns _
      ring
    _ ≤ (Q * B) * (finiteLayerCubeBudget c k * Real.exp (-c * (j : ℝ))) :=
      mul_le_mul_of_nonneg_left (finite_layer_cube_exp_sum_le hc k K j) (mul_nonneg hQ hB)
    _ = _ := by ring

variable {d : ℕ}

def sourceLayerSandwich {ε : ℝ≥0} {t : ℝ}
    (a b : SupportedComplexSourceFactor ε t d)
    (Z : FreeL2 d →L[ℂ] FreeL2 d) {K : ℕ} (ns : Fin 2 → Fin (K + 1)) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  (a.layer (ns 0).val).symbol.operator volume * Z *
    (b.layer (ns 1).val).symbol.operator volume

theorem sourceLayerSandwich_sum {ε : ℝ≥0} {t : ℝ}
    (a b : SupportedComplexSourceFactor ε t d)
    (Z : FreeL2 d →L[ℂ] FreeL2 d) (K : ℕ)
    (hK : ∀ u : SupportedComplexSourceFactor ε t d,
      (∑ n : Fin (K + 1), (u.layer n.val).symbol.operator volume) = u.symbol.operator volume) :
    (∑ ns : Fin 2 → Fin (K + 1), sourceLayerSandwich a b Z ns) =
      a.symbol.operator volume * Z * b.symbol.operator volume := by
  rw [sum_fin_function_succ 1]
  simp_rw [sum_fin_function_succ 0]
  simp only [sourceLayerSandwich, Fin.cons_zero, Fintype.sum_unique]
  change (∑ n : Fin (K + 1), ∑ m : Fin (K + 1),
    (a.layer n.val).symbol.operator volume * Z * (b.layer m.val).symbol.operator volume) = _
  simp_rw [mul_assoc, ← Finset.mul_sum, hK b]
  rw [← Finset.sum_mul, hK a]

theorem sourceLayerSandwich_projection_trace_sum {ε : ℝ≥0} {t : ℝ}
    (Ω : Opens (Point d)) (a b : SupportedComplexSourceFactor ε t d)
    (Z : FreeL2 d →L[ℂ] FreeL2 d) (K : ℕ)
    (hK : ∀ u : SupportedComplexSourceFactor ε t d,
      (∑ n : Fin (K + 1), (u.layer n.val).symbol.operator volume) = u.symbol.operator volume)
    (hc : ∀ ns : Fin 2 → Fin (K + 1),
      IsTraceClass (positionProjection Ω * sourceLayerSandwich a b Z ns)) :
    IsTraceClass (positionProjection Ω * (a.symbol.operator volume * Z * b.symbol.operator volume)) ∧
      (∑ ns : Fin 2 → Fin (K + 1),
        operatorTrace (positionProjection Ω * sourceLayerSandwich a b Z ns)) =
          operatorTrace (positionProjection Ω * (a.symbol.operator volume * Z *
            b.symbol.operator volume)) := by
  have h := operatorTrace_fintype_sum _ hc
  rw [← Finset.mul_sum, sourceLayerSandwich_sum a b Z K hK] at h
  exact ⟨h.1, h.2.symm⟩

theorem uniform_complex_source_cutoff_exponential (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, 0 ≤ L → ∀ f₀ : Point d → ℝ,
          ∀ hf₀ : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f₀,
            ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C D : ℝ, 0 ≤ C → 0 ≤ D →
              ∀ a b : SupportedComplexSourceFactor ε t d,
                a.factor.degree ≤ N → b.factor.degree ≤ M →
                  a.factor.bound ≤ C → b.factor.bound ≤ D →
                    ∀ s u : Finset (Fin d),
                      ComplexPhysicalBandSupported s a.factor.value →
                        ComplexPhysicalBandSupported u b.factor.value →
                          let A := spatialDensitySquareSandwich (spatialCutoffErrorSymbol hf₀)
                            ε (t + 1) a.symbol b.symbol
                          let R := Q * Real.exp (-sourcePositionWordRate ε * (max s.card u.card : ℕ))
                          IsTraceClass A ∧ operatorTrace A = 0 ∧ IsHilbertSchmidt A ∧
                            hilbertSchmidtNorm A ≤
                              Real.sqrt L * C * D * R * Real.sqrt (relativeHeatMass Ω hfinite) ∧
                            IsTraceClass (positionProjection Ω * A) ∧
                              ‖operatorTrace (positionProjection Ω * A)‖ ≤
                                Real.sqrt L * C * D * R * relativeHeatMass Ω hfinite := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_complex_source_layer_cutoff_exponential ε hT N M
  let c := sourcePositionWordRate ε
  have hc : 0 < c := sourcePositionWordRate_pos ε
  refine ⟨Q * finiteLayerCubeBudget c 2,
    mul_nonneg hQ (finiteLayerCubeBudget_nonneg hc 2), d₀, hd₀, ?_⟩
  intro d hd Ω hfinite hpos L hL f₀ hf₀ t ht htT C D hC hD a b ha hb haC hbD s u hs hu
  obtain ⟨K, hK⟩ := exists_uniform_finite_source_layer_cutoff ε t d
  let Z := momentumDoubleCommutator (supportedMomentumShellTime (d := d) ε (t + 1))
    (fourierConjugateSymbol (spatialCutoffErrorSymbol hf₀))
  let A := fun ns : Fin 2 → Fin (K + 1) => sourceLayerSandwich a b Z ns
  let R := Real.sqrt L * C * D * Q
  have hR : 0 ≤ R := by positivity
  have hB := relativeHeatMass_nonneg Ω hfinite hpos (hd₀.trans hd)
  have hl (ns : Fin 2 → Fin (K + 1)) :
      IsTraceClass (A ns) ∧ operatorTrace (A ns) = 0 ∧ IsHilbertSchmidt (A ns) ∧
        hilbertSchmidtNorm (A ns) ≤ R *
          Real.exp (-c * ((layerTupleMaximum ns : ℝ) + (max s.card u.card : ℕ))) *
            Real.sqrt (relativeHeatMass Ω hfinite) ∧
        IsTraceClass (positionProjection Ω * A ns) ∧
          ‖operatorTrace (positionProjection Ω * A ns)‖ ≤ R *
            Real.exp (-c * ((layerTupleMaximum ns : ℝ) + (max s.card u.card : ℕ))) *
              relativeHeatMass Ω hfinite := by
    have h := h₀ d hd Ω hfinite hpos L hL f₀ hf₀ t ht htT C D hC hD a b
      ha hb haC hbD s u hs hu (ns 0).val (ns 1).val
    dsimp only at h
    rw [← layerTupleMaximum_two] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans_eq (by dsimp only [R]; ring),
      h.2.2.2.2.1, h.2.2.2.2.2.trans_eq (by dsimp only [R]; ring)⟩
  have hsum := hilbertSchmidt_layer_cube_sum_le hc hR hB 2 K (max s.card u.card)
    A (fun ns => ⟨(hl ns).2.2.1, (hl ns).2.2.2.1⟩)
  have htrace := norm_layer_cube_sum_le hc hR hB 2 K (max s.card u.card)
    (fun ns => operatorTrace (positionProjection Ω * A ns)) (fun ns => (hl ns).2.2.2.2.2)
  have ht := operatorTrace_fintype_sum A (fun ns => (hl ns).1)
  have hp := sourceLayerSandwich_projection_trace_sum Ω a b Z K hK
    (fun ns => (hl ns).2.2.2.2.1)
  change IsHilbertSchmidt (∑ ns, sourceLayerSandwich a b Z ns) ∧
    hilbertSchmidtNorm (∑ ns, sourceLayerSandwich a b Z ns) ≤ _ at hsum
  rw [sourceLayerSandwich_sum a b Z K hK] at hsum
  change IsTraceClass (∑ ns, sourceLayerSandwich a b Z ns) ∧
    operatorTrace (∑ ns, sourceLayerSandwich a b Z ns) = _ at ht
  rw [sourceLayerSandwich_sum a b Z K hK] at ht
  have hz : operatorTrace (a.symbol.operator volume * Z * b.symbol.operator volume) = 0 := by
    rw [ht.2]
    exact Finset.sum_eq_zero (fun ns _ => (hl ns).2.1)
  change ‖∑ ns, operatorTrace (positionProjection Ω * sourceLayerSandwich a b Z ns)‖ ≤ _ at htrace
  rw [hp.2] at htrace
  dsimp only
  exact ⟨ht.1, hz, hsum.1,
    hsum.2.trans_eq (by dsimp only [R, finiteLayerCubeBudget]; ring),
    hp.1, htrace.trans_eq (by dsimp only [R]; ring)⟩

theorem uniform_spatial_cutoff_gradient_exponential (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, ∀ hL : 0 ≤ L, ∀ f₀ : Point d → ℝ,
          ∀ hf₀ : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f₀,
            ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C D : ℝ, 0 ≤ C → 0 ≤ D →
              ∀ a b : SupportedComplexSourceFactor ε t d,
                a.factor.degree ≤ N → b.factor.degree ≤ M →
                  a.factor.bound ≤ C → b.factor.bound ≤ D →
                    ∀ s u : Finset (Fin d),
                      ComplexPhysicalBandSupported s a.factor.value →
                        ComplexPhysicalBandSupported u b.factor.value →
                          let A := a.symbol.operator volume * spatialCutoffGradientOperator hf₀ hL
                            (supportedMomentumShellTime (d := d) ε (t + 1)) * b.symbol.operator volume
                          IsTraceClass A ∧ traceNorm A ≤
                            (L ^ 3 + L ^ 2) * C * D * Q *
                              Real.exp (-sourcePositionWordRate ε * (max s.card u.card : ℕ)) *
                                relativeHeatMass Ω hfinite := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_spatial_cutoff_gradient_layer_exponential ε hT N M
  let c := sourcePositionWordRate ε
  have hc : 0 < c := sourcePositionWordRate_pos ε
  refine ⟨Q * finiteLayerCubeBudget c 2,
    mul_nonneg hQ (finiteLayerCubeBudget_nonneg hc 2), d₀, hd₀, ?_⟩
  intro d hd Ω hfinite hpos L hL f₀ hf₀ t ht htT C D hC hD a b ha hb haC hbD s u hs hu
  obtain ⟨K, hK⟩ := exists_uniform_finite_source_layer_cutoff ε t d
  let Z := spatialCutoffGradientOperator hf₀ hL (supportedMomentumShellTime (d := d) ε (t + 1))
  let R := (L ^ 3 + L ^ 2) * C * D * Q
  have hR : 0 ≤ R := by positivity
  have hB := relativeHeatMass_nonneg Ω hfinite hpos (hd₀.trans hd)
  have hl (ns : Fin 2 → Fin (K + 1)) :
      IsTraceClass (sourceLayerSandwich a b Z ns) ∧
        traceNorm (sourceLayerSandwich a b Z ns) ≤ R *
          Real.exp (-c * ((layerTupleMaximum ns : ℝ) + (max s.card u.card : ℕ))) *
            relativeHeatMass Ω hfinite := by
    have h := h₀ d hd Ω hfinite L hL f₀ hf₀ t ht htT C D hC hD a b
      ha hb haC hbD s u hs hu (ns 0).val (ns 1).val
    dsimp only at h
    rw [← layerTupleMaximum_two] at h
    exact ⟨h.1, h.2⟩
  have hsum := traceNorm_layer_cube_sum_le hc hR hB 2 K (max s.card u.card)
    (sourceLayerSandwich a b Z) hl
  rw [sourceLayerSandwich_sum a b Z K hK] at hsum
  dsimp only
  exact ⟨hsum.1, hsum.2.trans_eq (by dsimp only [R]; ring)⟩

theorem uniform_scalar_density_source_exponential (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ q : BoundedSymbol (Point d), Integrable q.symbol →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C D : ℝ, 0 ≤ C → 0 ≤ D →
          ∀ a b : SupportedComplexSourceFactor ε t d,
            a.factor.degree ≤ N → b.factor.degree ≤ M →
              a.factor.bound ≤ C → b.factor.bound ≤ D →
                ∀ s u : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                  ComplexPhysicalBandSupported u b.factor.value →
                    let A := a.symbol.operator volume * fourierConjugateSymbol q *
                      b.symbol.operator volume
                    IsTraceClass A ∧ traceNorm A ≤ C * D * Q *
                      Real.exp (-sourcePositionWordRate ε * (max s.card u.card : ℕ)) *
                        weyl d 1 ((d : ℝ) / 2) * ∫ x : Point d, ‖q.symbol x‖ := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_scalar_density_source_layer_traceNorm ε hT N M
  let c := sourcePositionWordRate ε
  have hc : 0 < c := sourcePositionWordRate_pos ε
  refine ⟨Q * finiteLayerCubeBudget c 2,
    mul_nonneg hQ (finiteLayerCubeBudget_nonneg hc 2), d₀, hd₀, ?_⟩
  intro d hd q hq t ht htT C D hC hD a b ha hb haC hbD s u hs hu
  obtain ⟨K, hK⟩ := exists_uniform_finite_source_layer_cutoff ε t d
  let Z := fourierConjugateSymbol q
  let R := C * D * Q
  let B := weyl d 1 ((d : ℝ) / 2) * ∫ x : Point d, ‖q.symbol x‖
  have hR : 0 ≤ R := by positivity
  have hd4 := hd₀.trans hd
  have hw : 0 ≤ weyl d 1 ((d : ℝ) / 2) :=
    (weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)).le
  have hB : 0 ≤ B := mul_nonneg hw (integral_nonneg (fun x => norm_nonneg (q.symbol x)))
  have hac := (a.factor.control.mono_degree a.factor.bound_nonneg ha).mono_bound haC
  have hbc := (b.factor.control.mono_degree b.factor.bound_nonneg hb).mono_bound hbD
  have hl (ns : Fin 2 → Fin (K + 1)) :
      IsTraceClass (sourceLayerSandwich a b Z ns) ∧
        traceNorm (sourceLayerSandwich a b Z ns) ≤ R *
          Real.exp (-c * ((layerTupleMaximum ns : ℝ) + (max s.card u.card : ℕ))) * B := by
    have h := h₀ d hd q hq t ht htT C D hC hD a.factor.value b.factor.value
      a.source b.source a.factor.smooth b.factor.smooth hac hbc s u hs hu (ns 0).val (ns 1).val
    dsimp only at h
    refine ⟨h.1, h.2.trans ?_⟩
    have he := sourceCutoffGradient_exponent_le ε (ns 0).val (ns 1).val s.card u.card
    rw [← layerTupleMaximum_two] at he
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hR) hw)
      (integral_nonneg (fun x => norm_nonneg (q.symbol x)))).trans_eq
        (by dsimp only [R, B]; ring)
  have hsum := traceNorm_layer_cube_sum_le hc hR hB 2 K (max s.card u.card)
    (sourceLayerSandwich a b Z) hl
  rw [sourceLayerSandwich_sum a b Z K hK] at hsum
  dsimp only
  exact ⟨hsum.1, hsum.2.trans_eq (by dsimp only [R, B]; ring)⟩

end HighDimensionalNeumannPolya
