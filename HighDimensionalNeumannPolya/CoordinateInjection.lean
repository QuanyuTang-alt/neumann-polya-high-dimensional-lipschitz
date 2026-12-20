module

public import HighDimensionalNeumannPolya.ActiveParameterGrid

/-! Coordinate subspaces of dimension 24 containing a prescribed
direction. The projected displacement is exactly the original
coordinate difference, independently of the base translation. -/

@[expose] public noncomputable section
open Module
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya

variable {d : ℕ}

def noiseCoordinates (hd : 24 ≤ d) (i : Fin d) : Fin 24 ↪ Fin d where
  toFun j := Equiv.swap (Fin.castLE hd 0) i (Fin.castLE hd j)
  inj' j k h := by
    have he : Fin.castLE hd j = Fin.castLE hd k :=
      (Equiv.swap (Fin.castLE hd 0) i).injective h
    exact Fin.ext (congrArg (fun a : Fin d => a.val) he)

@[simp] theorem noiseCoordinates_zero (hd : 24 ≤ d) (i : Fin d) :
    noiseCoordinates hd i 0 = i :=
  Equiv.swap_apply_left (Fin.castLE hd 0) i

def noiseEmbedding (e : Fin 24 ↪ Fin d) : NoiseSpace →ₗᵢ[ℝ] ParameterSpace d := by
  let b := EuclideanSpace.basisFun (Fin 24) ℝ
  let f := (EuclideanSpace.basisFun (Fin d) ℝ) ∘ e
  let A := b.toBasis.constr ℝ f
  refine A.isometryOfOrthonormal (v := b.toBasis) b.orthonormal ?_
  have he : A ∘ b.toBasis = f := by
    funext i
    exact b.toBasis.constr_basis ℝ f i
  rw [he]
  exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.comp e e.injective

theorem noiseEmbedding_basis (e : Fin 24 ↪ Fin d) (i : Fin 24) :
    noiseEmbedding e (EuclideanSpace.basisFun (Fin 24) ℝ i) =
      EuclideanSpace.basisFun (Fin d) ℝ (e i) :=
  (EuclideanSpace.basisFun (Fin 24) ℝ).toBasis.constr_basis ℝ
    ((EuclideanSpace.basisFun (Fin d) ℝ) ∘ e) i

theorem noiseEmbedding_coordinate (e : Fin 24 ↪ Fin d) (i : Fin 24) (x : NoiseSpace) :
    noiseEmbedding e x (e i) = x i := by
  have h := (noiseEmbedding e).inner_map_map (EuclideanSpace.basisFun (Fin 24) ℝ i) x
  rw [noiseEmbedding_basis] at h
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
    map_one, one_mul] using h

theorem noiseEmbedding_adjoint (e : Fin 24 ↪ Fin d) (i : Fin 24) (y : ParameterSpace d) :
    (noiseEmbedding e).toContinuousLinearMap.adjoint y i = y (e i) := by
  have h := ContinuousLinearMap.adjoint_inner_right (noiseEmbedding e).toContinuousLinearMap
    (EuclideanSpace.basisFun (Fin 24) ℝ i) y
  simp only [LinearIsometry.coe_toContinuousLinearMap, noiseEmbedding_basis] at h
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
    map_one, one_mul] using h

theorem noiseEmbedding_zero (e : Fin 24 ↪ Fin d) (j : Fin d)
    (hj : j ∉ Finset.univ.image e) (x : NoiseSpace) : noiseEmbedding e x j = 0 := by
  let b := EuclideanSpace.basisFun (Fin 24) ℝ
  have he (i : Fin 24) : j ≠ e i := fun h => hj (h.symm ▸ Finset.mem_image_of_mem e
    (Finset.mem_univ i))
  change PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) j (noiseEmbedding e x) = 0
  rw [← b.sum_repr x, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, map_smul, noiseEmbedding_basis, EuclideanSpace.basisFun_apply]
  change _ • (EuclideanSpace.single (e i) (1:ℝ) j) = 0
  simp [he i]

theorem noiseEmbedding_le (e : Fin 24 ↪ Fin d) {δ : ℝ} (hδ : 0 < δ)
    {x : NoiseSpace} (hx : ∀ i, |x i| ≤ δ) (j : Fin d) : |noiseEmbedding e x j| ≤ δ := by
  by_cases hj : j ∈ Finset.univ.image e
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    rw [noiseEmbedding_coordinate]
    exact hx _
  · rw [noiseEmbedding_zero e j hj, abs_zero]
    exact hδ.le

end HighDimensionalNeumannPolya
