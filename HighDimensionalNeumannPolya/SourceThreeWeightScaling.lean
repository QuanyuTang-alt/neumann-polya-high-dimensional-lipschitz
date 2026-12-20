module

public import HighDimensionalNeumannPolya.SourceScaleIdealBounds

/-!
The actual source numerator splits into homogeneous quadratic and
cubic terms. Both complete unit weights are retained in its scaling
identity.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

section Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def sourceQuadraticNumerator (P U V S : H →L[ℂ] H) : H →L[ℂ] H :=
  V * P * U + U * P * V + S

def sourceCubicNumerator (P U K : H →L[ℂ] H) : H →L[ℂ] H :=
  -(U * P * K * P * U)

def sourceQuadraticReference (U V : H →L[ℂ] H) : H →L[ℂ] H :=
  V * U + U * V

def sourceCubicReference (U K : H →L[ℂ] H) : H →L[ℂ] H :=
  -(U * K * U)

theorem source_three_weight_scale_algebra (P U V K S : H →L[ℂ] H) (z : ℂ) :
    threeWeightNumerator P (z • U) (z • V) (z • K) (z ^ 2 • S) =
      z ^ 2 • sourceQuadraticNumerator P U V S +
        z ^ 3 • sourceCubicNumerator P U K := by
  simp only [threeWeightNumerator, sourceQuadraticNumerator, sourceCubicNumerator,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, smul_neg]
  module

theorem source_three_reference_scale_algebra (U V K : H →L[ℂ] H) (z : ℂ) :
    threeWeightReference (z • U) (z • V) (z • K) =
      z ^ 2 • sourceQuadraticReference U V + z ^ 3 • sourceCubicReference U K := by
  simp only [threeWeightReference, sourceQuadraticReference, sourceCubicReference,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, smul_neg]
  module

theorem source_scale_HS_algebra (P Pc U V B D F G : H →L[ℂ] H) (r : ℂ) :
    ![(1 + r • F) * ((r ^ 2 • U + r ^ 3 • V) * P -
        P * (r ^ 2 • B + r ^ 3 • D)) * (1 + r • G),
      (1 + r • G) * (P * (r ^ 2 • U + r ^ 3 • V) -
        (r ^ 2 • B + r ^ 3 • D) * P) * (1 + r • F),
      (1 + r • F) * (r ^ 2 • U + r ^ 3 • V) * Pc,
      Pc * (r ^ 2 • U + r ^ 3 • V) * (1 + r • F)] =
    ![sourceWeightedScaleModel (U * P - P * B) (V * P - P * D) F G r,
      sourceWeightedScaleModel (P * U - B * P) (P * V - D * P) G F r,
      sourceWeightedScaleModel (U * Pc) (V * Pc) F 0 r,
      sourceWeightedScaleModel (Pc * U) (Pc * V) 0 F r] := by
  apply funext
  intro k
  fin_cases k <;>
    simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', sourceWeightedScaleModel,
      smul_zero, add_zero,
      mul_one, one_mul, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      smul_sub, smul_add, mul_assoc]
  all_goals abel

theorem source_scale_trace_algebra (P Pc U V B D G : H →L[ℂ] H) (r : ℂ) :
    ![(1 + r • G) * P * ((r ^ 2 • U + r ^ 3 • V) * P -
        P * (r ^ 2 • B + r ^ 3 • D)) * (1 + r • G) * P,
      Pc * (r ^ 2 • U + r ^ 3 • V) * Pc] =
    ![sourceWeightedScaleModel (P * (U * P - P * B)) (P * (V * P - P * D)) G G r * P,
      sourceWeightedScaleModel (Pc * U * Pc) (Pc * V * Pc) 0 0 r] := by
  apply funext
  intro k
  fin_cases k <;>
    simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', sourceWeightedScaleModel,
      smul_zero, add_zero,
      mul_one, one_mul, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      smul_sub, smul_add, mul_assoc]
  abel

end Algebra

variable {d : ℕ}

def sourceThreeWeightQuadratic (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ}
    (a x : SupportedComplexSourceFactor ε t d) : FreeL2 d →L[ℂ] FreeL2 d :=
  sourceQuadraticNumerator (positionProjection Ω) (a.symbol.operator volume)
    (x.symbol.operator volume) (complexSourcePositionOperator Ω hτ
      a.factor.smooth a.factor.smooth a.source a.source .square)

theorem sourceThreeWeightNumerator_scale (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ}
    (a x h : SupportedComplexSourceFactor ε t d) (z : ℂ) :
    sourceThreeWeightNumerator Ω hτ (a.scale z) (x.scale z) (h.scale z) =
      z ^ 2 • sourceThreeWeightQuadratic Ω hτ a x +
        z ^ 3 • sourceCubicNumerator (positionProjection Ω)
          (a.symbol.operator volume) (h.symbol.operator volume) := by
  unfold sourceThreeWeightNumerator
  rw [a.scale_operator, x.scale_operator, h.scale_operator,
    complexSourcePosition_square_scale Ω hτ a a z z]
  rw [← pow_two]
  exact source_three_weight_scale_algebra _ _ _ _ _ z

theorem sourceThreeWeightReference_scale {ε : ℝ≥0} {t : ℝ}
    (a x h : SupportedComplexSourceFactor ε t d) (z : ℂ) :
    threeWeightReference ((a.scale z).symbol.operator volume)
      ((x.scale z).symbol.operator volume) ((h.scale z).symbol.operator volume) =
      z ^ 2 • sourceQuadraticReference (a.symbol.operator volume) (x.symbol.operator volume) +
        z ^ 3 • sourceCubicReference (a.symbol.operator volume) (h.symbol.operator volume) := by
  rw [a.scale_operator, x.scale_operator, h.scale_operator]
  exact source_three_reference_scale_algebra _ _ _ z

theorem sourceThreeWeightNumerator_congr_operators (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ}
    (a x h a' x' h' : SupportedComplexSourceFactor ε t d)
    (ha : a.symbol.operator volume = a'.symbol.operator volume)
    (hx : x.symbol.operator volume = x'.symbol.operator volume)
    (hh : h.symbol.operator volume = h'.symbol.operator volume) :
    sourceThreeWeightNumerator Ω hτ a x h = sourceThreeWeightNumerator Ω hτ a' x' h' := by
  change threeWeightNumerator (positionProjection Ω) (a.symbol.operator volume)
    (x.symbol.operator volume) (h.symbol.operator volume)
    (a.symbol.operator volume * (_ * a.symbol.operator volume)) =
      threeWeightNumerator (positionProjection Ω) (a'.symbol.operator volume)
        (x'.symbol.operator volume) (h'.symbol.operator volume)
        (a'.symbol.operator volume * (_ * a'.symbol.operator volume))
  rw [ha, hx, hh]

def sourceFiniteHSProducts (Ω : Opens (Point d)) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} (a x h f v : SupportedComplexSourceFactor ε t d) :
    Fin 4 → FreeL2 d →L[ℂ] FreeL2 d :=
  let P := positionProjection Ω
  let Pc := positionComplement Ω
  let T := sourceThreeWeightNumerator Ω hτ a x h
  let ν := threeWeightReference (a.symbol.operator volume)
    (x.symbol.operator volume) (h.symbol.operator volume)
  let F := 1 + f.symbol.operator volume
  let H := 1 + v.symbol.operator volume
  ![F * (T * P - P * ν) * H, H * (P * T - ν * P) * F, F * T * Pc, Pc * T * F]

def sourceFiniteTraceProducts (Ω : Opens (Point d)) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} (a x h v : SupportedComplexSourceFactor ε t d) :
    Fin 2 → FreeL2 d →L[ℂ] FreeL2 d :=
  let P := positionProjection Ω
  let Pc := positionComplement Ω
  let T := sourceThreeWeightNumerator Ω hτ a x h
  let ν := threeWeightReference (a.symbol.operator volume)
    (x.symbol.operator volume) (h.symbol.operator volume)
  let H := 1 + v.symbol.operator volume
  ![H * P * (T * P - P * ν) * H * P, Pc * T * Pc]

theorem sourceFiniteHSProducts_congr_operators (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ}
    (a x h f v a' x' h' f' v' : SupportedComplexSourceFactor ε t d)
    (ha : a.symbol.operator volume = a'.symbol.operator volume)
    (hx : x.symbol.operator volume = x'.symbol.operator volume)
    (hh : h.symbol.operator volume = h'.symbol.operator volume)
    (hf : f.symbol.operator volume = f'.symbol.operator volume)
    (hv : v.symbol.operator volume = v'.symbol.operator volume) :
    sourceFiniteHSProducts Ω hτ a x h f v = sourceFiniteHSProducts Ω hτ a' x' h' f' v' := by
  have hnum := sourceThreeWeightNumerator_congr_operators Ω hτ a x h a' x' h' ha hx hh
  simp only [sourceFiniteHSProducts, hnum, ha, hx, hh, hf, hv]

theorem sourceFiniteTraceProducts_congr_operators (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ}
    (a x h v a' x' h' v' : SupportedComplexSourceFactor ε t d)
    (ha : a.symbol.operator volume = a'.symbol.operator volume)
    (hx : x.symbol.operator volume = x'.symbol.operator volume)
    (hh : h.symbol.operator volume = h'.symbol.operator volume)
    (hv : v.symbol.operator volume = v'.symbol.operator volume) :
    sourceFiniteTraceProducts Ω hτ a x h v = sourceFiniteTraceProducts Ω hτ a' x' h' v' := by
  have hnum := sourceThreeWeightNumerator_congr_operators Ω hτ a x h a' x' h' ha hx hh
  simp only [sourceFiniteTraceProducts, hnum, ha, hx, hh, hv]

set_option maxHeartbeats 600000 in
theorem sourceFiniteHSProducts_scale_reconstruction (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ}
    (a x h f v : SupportedComplexSourceFactor ε t d) (z : ℂ) (k : Fin 4) :
    sourceFiniteHSProducts Ω hτ (a.scale z) (x.scale z) (h.scale z) (f.scale z) (v.scale z) k =
      ∑ i : Fin 4, sourceScaleCoefficient z i •
        sourceFiniteHSProducts Ω hτ
          (a.scale ((i.val + 1 : ℕ) : ℂ)) (x.scale ((i.val + 1 : ℕ) : ℂ))
          (h.scale ((i.val + 1 : ℕ) : ℂ)) (f.scale ((i.val + 1 : ℕ) : ℂ))
          (v.scale ((i.val + 1 : ℕ) : ℂ)) k := by
  let P := positionProjection Ω
  let Pc := positionComplement Ω
  let U := sourceThreeWeightQuadratic Ω hτ a x
  let V := sourceCubicNumerator P (a.symbol.operator volume) (h.symbol.operator volume)
  let B := sourceQuadraticReference (a.symbol.operator volume) (x.symbol.operator volume)
  let D := sourceCubicReference (a.symbol.operator volume) (h.symbol.operator volume)
  let F := f.symbol.operator volume
  let G := v.symbol.operator volume
  have he (r : ℂ) :
      sourceFiniteHSProducts Ω hτ (a.scale r) (x.scale r) (h.scale r) (f.scale r) (v.scale r) =
      ![sourceWeightedScaleModel (U * P - P * B) (V * P - P * D) F G r,
        sourceWeightedScaleModel (P * U - B * P) (P * V - D * P) G F r,
        sourceWeightedScaleModel (U * Pc) (V * Pc) F 0 r,
        sourceWeightedScaleModel (Pc * U) (Pc * V) 0 F r] := by
    unfold sourceFiniteHSProducts
    simp only [sourceThreeWeightNumerator_scale, sourceThreeWeightReference_scale,
      f.scale_operator, v.scale_operator]
    exact source_scale_HS_algebra P Pc U V B D F G r
  simp only [he]
  fin_cases k <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ']
  all_goals exact sourceWeightedScaleModel_reconstruction _ _ _ _ z

set_option maxHeartbeats 600000 in
theorem sourceFiniteTraceProducts_scale_reconstruction (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ}
    (a x h v : SupportedComplexSourceFactor ε t d) (z : ℂ) (k : Fin 2) :
    sourceFiniteTraceProducts Ω hτ (a.scale z) (x.scale z) (h.scale z) (v.scale z) k =
      ∑ i : Fin 4, sourceScaleCoefficient z i •
        sourceFiniteTraceProducts Ω hτ
          (a.scale ((i.val + 1 : ℕ) : ℂ)) (x.scale ((i.val + 1 : ℕ) : ℂ))
          (h.scale ((i.val + 1 : ℕ) : ℂ)) (v.scale ((i.val + 1 : ℕ) : ℂ)) k := by
  let P := positionProjection Ω
  let Pc := positionComplement Ω
  let U := sourceThreeWeightQuadratic Ω hτ a x
  let V := sourceCubicNumerator P (a.symbol.operator volume) (h.symbol.operator volume)
  let B := sourceQuadraticReference (a.symbol.operator volume) (x.symbol.operator volume)
  let D := sourceCubicReference (a.symbol.operator volume) (h.symbol.operator volume)
  let G := v.symbol.operator volume
  have he (r : ℂ) :
      sourceFiniteTraceProducts Ω hτ (a.scale r) (x.scale r) (h.scale r) (v.scale r) =
      ![sourceWeightedScaleModel (P * (U * P - P * B)) (P * (V * P - P * D)) G G r * P,
        sourceWeightedScaleModel (Pc * U * Pc) (Pc * V * Pc) 0 0 r] := by
    unfold sourceFiniteTraceProducts
    simp only [sourceThreeWeightNumerator_scale, sourceThreeWeightReference_scale, v.scale_operator]
    exact source_scale_trace_algebra P Pc U V B D G r
  simp only [he]
  fin_cases k <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ']
  · rw [sourceWeightedScaleModel_reconstruction _ _ _ _ z, Finset.sum_mul]
    simp only [smul_mul_assoc]
  · exact sourceWeightedScaleModel_reconstruction _ _ _ _ z

end HighDimensionalNeumannPolya
