module

public import HighDimensionalNeumannPolya.PrimaryTranslation
public import HighDimensionalNeumannPolya.UnitVolumeChart

/-! Exchanging a coordinate with an extra real variable. This is
an exact disintegration of the primary law and is used also for
signed (relative) averages. -/

@[expose] public noncomputable section
open MeasureTheory Filter Module
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)

variable {d : ℕ}

def replaceCoordinate (i : Fin d) (r : Point d) (s : ℝ) :=
  r + (s-r i) • EuclideanSpace.basisFun (Fin d) ℝ i

theorem replaceCoordinate_continuous (i : Fin d) :
    Continuous (fun p : Point d × ℝ => replaceCoordinate i p.1 p.2) := by
  unfold replaceCoordinate
  fun_prop

@[simp] theorem replaceCoordinate_eq (i : Fin d) (r : Point d) (s : ℝ) :
    replaceCoordinate i r s i = s := by
  simp [replaceCoordinate]

theorem replaceCoordinate_ne {i j : Fin d} (h : j ≠ i) (r : Point d) (s : ℝ) :
    replaceCoordinate i r s j = r j := by
  simp [replaceCoordinate,h]

@[simp] theorem replaceCoordinate_twice (i : Fin d) (r : Point d) (s t : ℝ) :
    replaceCoordinate i (replaceCoordinate i r s) t = replaceCoordinate i r t := by
  ext j
  by_cases h : j = i
  · subst j; simp
  · simp only [replaceCoordinate_ne h]

@[simp] theorem replaceCoordinate_self (i : Fin d) (r : Point d) :
    replaceCoordinate i r (r i) = r := by simp [replaceCoordinate]

def exchangeCoordinate (i : Fin d) (x : WithLp 2 (Point d × ℝ)) :=
  WithLp.toLp 2 (replaceCoordinate i x.fst x.snd, x.fst i)

theorem exchange_twice (i : Fin d) : Function.Involutive (exchangeCoordinate i) := by
  intro x
  change WithLp.toLp 2 (replaceCoordinate i (replaceCoordinate i x.fst x.snd) (x.fst i),
    replaceCoordinate i x.fst x.snd i) = x
  rw [replaceCoordinate_eq,replaceCoordinate_twice,replaceCoordinate_self]
  rfl

theorem replaceCoordinate_norm (i : Fin d) (r : Point d) (s : ℝ) :
    ‖replaceCoordinate i r s‖^2 + ‖r i‖^2 = ‖r‖^2 + ‖s‖^2 := by
  rw [replaceCoordinate,norm_add_sq_real,inner_smul_right,norm_smul,
    (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one,mul_one,real_inner_comm,
    EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
  simp only [map_one,one_mul,Real.norm_eq_abs,sq_abs]
  ring

def exchangeIsometry (i : Fin d) :
    WithLp 2 (Point d × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (Point d × ℝ) where
  toFun := exchangeCoordinate i
  invFun := exchangeCoordinate i
  left_inv := exchange_twice i
  right_inv := exchange_twice i
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change replaceCoordinate i (x.fst + y.fst) (x.snd + y.snd) =
        replaceCoordinate i x.fst x.snd + replaceCoordinate i y.fst y.snd
      unfold replaceCoordinate
      rw [PiLp.add_apply,add_sub_add_comm,add_smul]
      abel
    · rfl
  map_smul' a x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change replaceCoordinate i (a • x.fst) (a * x.snd) =
        a • replaceCoordinate i x.fst x.snd
      rw [replaceCoordinate,replaceCoordinate,PiLp.smul_apply,smul_eq_mul,← mul_sub,
        smul_add,smul_smul]
    · rfl
  norm_map' x := by
    change ‖exchangeCoordinate i x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    exact replaceCoordinate_norm i x.fst x.snd

theorem exchangeCoordinate_volume (i : Fin d) :
    MeasurePreserving (fun p : Point d × ℝ => (replaceCoordinate i p.1 p.2,p.1 i))
      (volume.prod volume) (volume.prod volume) := by
  have he := (WithLp.volume_preserving_ofLp (Point d) ℝ).comp
    ((exchangeIsometry i).measurePreserving.comp (WithLp.volume_preserving_toLp (Point d) ℝ))
  exact he

end HighDimensionalNeumannPolya
