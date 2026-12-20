module

public import HighDimensionalNeumannPolya.GridSourceSquare
public import HighDimensionalNeumannPolya.CommRowIntegral

/-! Passing from the position projection to the actual cutoff. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
namespace GridSource
variable (C : GridSource d)

theorem commRow_p {f : Point d → ℝ} (hc : Continuous f) (hi : Integrable (fun x => f x^2)) :
    Integrable (Function.uncurry (commRow C.p f)) (volume.prod volume) :=
  (commRow_integrable_bound (spatialCutoffPositionSymbol C.cut) C.int_p C.p_real hc hi).1

theorem commRow_chi {f : Point d → ℝ} (hc : Continuous f) (hi : Integrable (fun x => f x^2)) :
    Integrable (Function.uncurry (commRow C.χ f)) (volume.prod volume) :=
  (commRow_integrable_bound (positionSymbol C.Ω) C.int_χ C.χ_real hc hi).1

theorem commRow_transfer (f : Point d → ℝ) (ξ η : Point d) :
    commRow C.p f ξ η ≤ 2*(commRow C.χ f ξ η + commRow C.err f ξ η) := by
  simp only [commRow,powerKernel,C.fourier_err]
  rw [← mul_add,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h := norm_le_norm_sub_add (𝓕 C.p (ξ-η)) (𝓕 C.χ (ξ-η))
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,
    sq_nonneg (‖𝓕 C.χ (ξ-η)‖ - ‖𝓕 C.p (ξ-η) - 𝓕 C.χ (ξ-η)‖)]

theorem commMass_transfer {f : Point d → ℝ} (hc : Continuous f) (hi : Integrable (fun x => f x^2))
    {K : ℝ} (hk : 0 ≤ K) (hh : commPower C.χ f ≤ ENNReal.ofReal K) :
    commMass C.p f ≤ 2*(K + 4*(∫ ξ, f ξ^2)*C.price) := by
  have hm := C.commRow_chi hc hi
  have hχ := (ENNReal.ofReal_le_ofReal_iff hk).mp ((commPower_eq C.int_χ hc hm).symm.le.trans hh)
  obtain ⟨he,hb⟩ := commRow_integrable_bound (spatialCutoffErrorSymbol C.cut)
    C.int_err C.err_real hc hi
  change Integrable (Function.uncurry (commRow C.err f)) (volume.prod volume) at he
  change commMass C.err f ≤ 4*(∫ ξ, f ξ^2)*(∫ x, ‖C.err x‖^2) at hb
  have h₁ := integral_mono (C.commRow_p hc hi) ((hm.add he).const_mul 2)
    (fun z => C.commRow_transfer f z.1 z.2)
  simp only [Pi.add_apply] at h₁
  rw [integral_const_mul,integral_add hm he] at h₁
  have hn : 0 ≤ ∫ ξ, f ξ^2 := integral_nonneg fun _ => sq_nonneg _
  exact h₁.trans (mul_le_mul_of_nonneg_left (add_le_add hχ
    (hb.trans (mul_le_mul_of_nonneg_left C.err_sq_le (by positivity)))) (by norm_num))

end GridSource
end HighDimensionalNeumannPolya
