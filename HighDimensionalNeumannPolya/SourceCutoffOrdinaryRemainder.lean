module

public import HighDimensionalNeumannPolya.SourceCutoffQuadratic
public import HighDimensionalNeumannPolya.SourceCutoffRepeatedQuadratic

/-!
The complete ordinary cutoff remainder, including both linear terms,
both projected quadratic terms, the repeated-error term, and the
full gradient term. Every estimate is derived for the actual source
operators before the nuclear triangle inequality is applied.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourceCutoffOrdinaryRemainder {ε : ℝ≥0} {t : ℝ}
    {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (a x h : SupportedComplexSourceFactor ε t d) : FreeL2 d →L[ℂ] FreeL2 d :=
  x.symbol.operator volume * spatialCutoffErrorOperator hf * a.symbol.operator volume +
    a.symbol.operator volume * spatialCutoffErrorOperator hf * x.symbol.operator volume -
      a.symbol.operator volume * spatialCutoffErrorOperator hf * h.symbol.operator volume *
        positionProjection Ω * a.symbol.operator volume -
      a.symbol.operator volume * positionProjection Ω * h.symbol.operator volume *
        spatialCutoffErrorOperator hf * a.symbol.operator volume -
      a.symbol.operator volume * spatialCutoffErrorOperator hf * h.symbol.operator volume *
        spatialCutoffErrorOperator hf * a.symbol.operator volume +
      (2 : ℂ) • (a.symbol.operator volume * spatialCutoffGradientOperator hf hL
        (supportedMomentumShellTime (d := d) ε (t + 1)) * a.symbol.operator volume)

set_option maxHeartbeats 1600000 in
theorem uniform_source_cutoff_ordinary_remainder (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, ∀ hL : 0 ≤ L, ∀ f : Point d → ℝ,
          ∀ hf : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f,
            ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C : ℝ, 0 ≤ C →
              ∀ a x h k : SupportedComplexSourceFactor ε t d,
                a.factor.degree ≤ N → x.factor.degree ≤ N →
                  h.factor.degree ≤ N → k.factor.degree ≤ N →
                    a.factor.bound ≤ C → x.factor.bound ≤ C →
                      h.factor.bound ≤ C → k.factor.bound ≤ C →
                        h.symbol.operator volume = k.symbol.operator volume * k.symbol.operator volume →
                          ∀ s : Finset (Fin d),
                            ComplexPhysicalBandSupported s a.factor.value →
                              ComplexPhysicalBandSupported s x.factor.value →
                                IsTraceClass (sourceCutoffOrdinaryRemainder hf hL a x h) ∧
                                  traceNorm (sourceCutoffOrdinaryRemainder hf hL a x h) ≤
                                    (7 * L + 2 * Real.sqrt L + 2 * (L ^ 3 + L ^ 2)) *
                                      (1 + C) ^ 4 * Q *
                                        Real.exp (-sourcePositionWordRate ε * (s.card : ℝ)) *
                                          relativeHeatMass Ω hfinite := by
  obtain ⟨Qs, hQs, Ds, hDs, hs⟩ := uniform_source_scalar_cutoff_nuclear ε hT N N
  obtain ⟨Qp, hQp, Dp, _, hp⟩ := uniform_source_cutoff_projected_quadratic ε hT N
  obtain ⟨Qr, hQr, Dr, _, hr⟩ := uniform_source_cutoff_reverse_projected_quadratic ε hT N
  obtain ⟨Qk, hQk, Dk, _, hk⟩ := uniform_source_cutoff_repeated_quadratic ε hT N
  obtain ⟨Qg, hQg, Dg, _, hg⟩ := uniform_spatial_cutoff_gradient_exponential ε hT N N
  let Q := Qs + Qp + Qr + Qk + Qg
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hsQ : Qs ≤ Q := by dsimp only [Q]; linarith
  have hpQ : Qp ≤ Q := by dsimp only [Q]; linarith
  have hrQ : Qr ≤ Q := by dsimp only [Q]; linarith
  have hkQ : Qk ≤ Q := by dsimp only [Q]; linarith
  have hgQ : Qg ≤ Q := by dsimp only [Q]; linarith
  refine ⟨Q, hQ, max Ds (max Dp (max Dr (max Dk Dg))),
    hDs.trans (le_max_left _ _), ?_⟩
  intro d hd Ω hfinite hpos L hL f hf t ht htT C hC a x h k ha hx hh hkd
    haC hxC hhC hkC hhk s hsa hsx
  have hds : Ds ≤ d := (le_max_left Ds _).trans hd
  have hdp : Dp ≤ d := ((le_max_left Dp _).trans (le_max_right Ds _)).trans hd
  have hdr : Dr ≤ d :=
    ((le_max_left Dr _).trans ((le_max_right Dp _).trans (le_max_right Ds _))).trans hd
  have hdk : Dk ≤ d :=
    ((le_max_left Dk Dg).trans ((le_max_right Dr _).trans
      ((le_max_right Dp _).trans (le_max_right Ds _)))).trans hd
  have hdg : Dg ≤ d :=
    ((le_max_right Dk Dg).trans ((le_max_right Dr _).trans
      ((le_max_right Dp _).trans (le_max_right Ds _)))).trans hd
  have hl₁ := hs d hds Ω hfinite hpos L hL f hf t ht htT C C hC hC
    x a hx ha hxC haC s s hsx hsa
  have hl₂ := hs d hds Ω hfinite hpos L hL f hf t ht htT C C hC hC
    a x ha hx haC hxC s s hsa hsx
  have hpr := hp d hdp Ω hfinite hpos L hL f hf t ht htT C hC
    a a h ha ha hh haC haC hhC s hsa hsa
  have hrv := hr d hdr Ω hfinite hpos L hL f hf t ht htT C hC
    a a h ha ha hh haC haC hhC s hsa hsa
  have hkr := hk d hdk Ω hfinite hpos L hL f hf t ht htT C hC
    a a k ha ha hkd haC haC hkC s hsa hsa
  have hgr := hg d hdg Ω hfinite hpos L hL f hf t ht htT C C hC hC
    a a ha ha haC haC s s hsa hsa
  dsimp only at hl₁ hl₂ hpr hrv hkr hgr
  rw [← hhk] at hkr
  simp only [max_self] at hl₁ hl₂ hgr
  let η := Real.exp (-sourcePositionWordRate ε * (s.card : ℝ))
  let S := (1 + C) ^ 4 * Q * η * relativeHeatMass Ω hfinite
  have hη : 0 ≤ η := (Real.exp_pos _).le
  have hB := relativeHeatMass_nonneg Ω hfinite hpos (hDs.trans hds)
  have hC1 : 1 ≤ 1 + C := by linarith
  have hC2 : C ^ 2 ≤ (1 + C) ^ 4 :=
    (pow_le_pow_left₀ hC (by linarith) 2).trans (pow_le_pow_right₀ hC1 (by decide))
  have hC3 : (1 + C) ^ 3 ≤ (1 + C) ^ 4 := pow_le_pow_right₀ hC1 (by decide)
  have h₁b : traceNorm
      (x.symbol.operator volume * spatialCutoffErrorOperator hf * a.symbol.operator volume) ≤ L * S := by
    apply hl₁.2.trans
    calc
      _ = L * (C ^ 2) * Qs * η * relativeHeatMass Ω hfinite := by dsimp only [η]; ring
      _ ≤ L * (1 + C) ^ 4 * Q * η * relativeHeatMass Ω hfinite := by gcongr
      _ = _ := by dsimp only [S]; ring
  have h₂b : traceNorm
      (a.symbol.operator volume * spatialCutoffErrorOperator hf * x.symbol.operator volume) ≤ L * S := by
    apply hl₂.2.trans
    calc
      _ = L * (C ^ 2) * Qs * η * relativeHeatMass Ω hfinite := by dsimp only [η]; ring
      _ ≤ L * (1 + C) ^ 4 * Q * η * relativeHeatMass Ω hfinite := by gcongr
      _ = _ := by dsimp only [S]; ring
  have hpb : traceNorm (a.symbol.operator volume * spatialCutoffErrorOperator hf *
      h.symbol.operator volume * positionProjection Ω * a.symbol.operator volume) ≤
        (2 * L + Real.sqrt L) * S := by
    apply hpr.2.trans
    change (2 * L + Real.sqrt L) * (1 + C) ^ 3 * Qp * η * relativeHeatMass Ω hfinite ≤ _
    dsimp only [S]
    calc
      _ ≤ (2 * L + Real.sqrt L) * (1 + C) ^ 4 * Q * η * relativeHeatMass Ω hfinite := by gcongr
      _ = _ := by ring
  have hrb : traceNorm (a.symbol.operator volume * positionProjection Ω *
      h.symbol.operator volume * spatialCutoffErrorOperator hf * a.symbol.operator volume) ≤
        (2 * L + Real.sqrt L) * S := by
    apply hrv.2.trans
    change (2 * L + Real.sqrt L) * (1 + C) ^ 3 * Qr * η * relativeHeatMass Ω hfinite ≤ _
    dsimp only [S]
    calc
      _ ≤ (2 * L + Real.sqrt L) * (1 + C) ^ 4 * Q * η * relativeHeatMass Ω hfinite := by gcongr
      _ = _ := by ring
  have hkb : traceNorm (a.symbol.operator volume * spatialCutoffErrorOperator hf *
      h.symbol.operator volume * spatialCutoffErrorOperator hf * a.symbol.operator volume) ≤ L * S := by
    apply hkr.2.trans
    change L * (1 + C) ^ 4 * Qk * η * relativeHeatMass Ω hfinite ≤ _
    dsimp only [S]
    calc
      _ ≤ L * (1 + C) ^ 4 * Q * η * relativeHeatMass Ω hfinite := by gcongr
      _ = _ := by ring
  have hgb : traceNorm (a.symbol.operator volume * spatialCutoffGradientOperator hf hL
      (supportedMomentumShellTime (d := d) ε (t + 1)) * a.symbol.operator volume) ≤
        (L ^ 3 + L ^ 2) * S := by
    apply hgr.2.trans
    calc
      _ = (L ^ 3 + L ^ 2) * C ^ 2 * Qg * η * relativeHeatMass Ω hfinite := by dsimp only [η]; ring
      _ ≤ (L ^ 3 + L ^ 2) * (1 + C) ^ 4 * Q * η * relativeHeatMass Ω hfinite := by gcongr
      _ = _ := by dsimp only [S]; ring
  have hg₂ : traceNorm ((2 : ℂ) •
      (a.symbol.operator volume * spatialCutoffGradientOperator hf hL
        (supportedMomentumShellTime (d := d) ε (t + 1)) * a.symbol.operator volume)) ≤
      2 * (L ^ 3 + L ^ 2) * S := by
    rw [traceNorm_smul hgr.1]
    norm_num
    exact (mul_le_mul_of_nonneg_left hgb (by norm_num)).trans_eq (by ring)
  have ht := (((hl₁.1.add hl₂.1).sub hpr.1).sub hrv.1).sub hkr.1
  refine ⟨ht.add (hgr.1.smul _), ?_⟩
  apply (traceNorm_add_le ht (hgr.1.smul _)).trans
  apply (add_le_add
    ((traceNorm_sub_le ((hl₁.1.add hl₂.1).sub hpr.1 |>.sub hrv.1) hkr.1).trans
      (add_le_add
        ((traceNorm_sub_le ((hl₁.1.add hl₂.1).sub hpr.1) hrv.1).trans
          (add_le_add
            ((traceNorm_sub_le (hl₁.1.add hl₂.1) hpr.1).trans
              (add_le_add ((traceNorm_add_le hl₁.1 hl₂.1).trans (add_le_add h₁b h₂b)) hpb))
            hrb)) hkb)) hg₂).trans_eq
  dsimp only [S, η]
  ring

end HighDimensionalNeumannPolya
