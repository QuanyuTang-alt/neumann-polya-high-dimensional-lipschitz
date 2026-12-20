module

public import HighDimensionalNeumannPolya.GridSplitActions
public import HighDimensionalNeumannPolya.PrimarySplittingRowProducts

/-! Telescoping the products in a rotation row, retaining the actual
sequence of coordinates in the small trace charge. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem gridBracket_product (b : OrthonormalBasis ι ℂ H) (A : H →L[ℂ] H) (u v : ι → ℝ) :
    gridBracket b A (fun i => u i * v i) =
      gridBracket b A u * basisDiag b v + basisDiag b u * gridBracket b A v := by
  rw [gridBracket,gridBracket,gridBracket,← basisDiag_mul,sub_mul,mul_sub]
  simp only [mul_assoc]
  abel

theorem GridSplit.rotationProduct {s : PrimaryRotationFactor d → ℝ}
    (h : ∀ q, GridSplit b y g (gridBracket b A (primaryRotationFactorValue q ∘ y)) (s q) r m)
    (fs : List (PrimaryRotationFactor d)) :
    GridSplit b y g (gridBracket b A (primaryRotationProduct fs ∘ y))
      (fs.map s).sum (fs.length*r) (fs.length*m) := by
  induction fs with
  | nil =>
    simp only [Function.comp_def,primaryRotationProduct_nil,gridBracket,basisDiag_one,one_mul,
      mul_one,sub_self,List.map_nil,List.sum_nil,List.length_nil,Nat.cast_zero,zero_mul]
    exact GridSplit.small (by simp)
  | cons q fs ih =>
    change GridSplit b y g (gridBracket b A (fun i => (primaryRotationFactorValue q ∘ y) i *
      (primaryRotationProduct fs ∘ y) i)) _ _ _
    rw [gridBracket_product]
    have h₁ := (h q).right (a:=primaryRotationProduct fs ∘ y)
      (fun i => primaryRotationProduct_norm_le fs (y i))
    have h₂ := ih.left (a:=primaryRotationFactorValue q ∘ y)
      (fun i => primaryRotationFactorValue_norm_le q (y i))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (h₁.add h₂).mono le_rfl (le_of_eq (by ring)) (le_of_eq (by ring))

def rotationRowCharge (qs : List (PrimaryAngularStep d)) (i n : PrimarySlots qs.length)
    (s : PrimaryRotationFactor d → ℝ) :=
  ((primarySplittingRowFactors qs i n).getD [] |>.map s).sum

def gridRotationEntry (y : ι → Point d) (qs : List (PrimaryAngularStep d))
    (i n : PrimarySlots qs.length) (a : ι) := primarySplittingMatrix qs (y a) i n

theorem GridSplit.rotationEntry {s : PrimaryRotationFactor d → ℝ}
    (h : ∀ q, GridSplit b y g (gridBracket b A (primaryRotationFactorValue q ∘ y)) (s q) r m)
    (hr : 0 ≤ r) (hm : 0 ≤ m)
    (qs : List (PrimaryAngularStep d)) (i n : PrimarySlots qs.length) :
    GridSplit b y g (gridBracket b A (gridRotationEntry y qs i n))
      (rotationRowCharge qs i n s)
      (primaryRowStage qs.length i * r) (primaryRowStage qs.length i * m) := by
  cases he : primarySplittingRowFactors qs i n with
  | none =>
    have he' : gridRotationEntry y qs i n = fun _ => 0 := by
      funext a
      simp only [gridRotationEntry,primarySplittingMatrix_entry_eq_product,he,Option.elim_none]
    simp only [rotationRowCharge,he,Option.getD_none,List.map_nil,List.sum_nil,he',gridBracket,
      basisDiag_zero,zero_mul,mul_zero,sub_self]
    exact (GridSplit.small (by simp : traceNorm (0 : H →L[ℂ] H) ≤ 0)).mono
      le_rfl (by positivity) (by positivity)
  | some fs =>
    have he' : gridRotationEntry y qs i n = primaryRotationProduct fs ∘ y := by
      funext a
      simp only [gridRotationEntry,primarySplittingMatrix_entry_eq_product,he,
        Option.elim_some,Function.comp_apply]
    have hl : (fs.length:ℝ) ≤ primaryRowStage qs.length i :=
      Nat.cast_le.mpr (primarySplittingRowFactors_length_le qs i n fs he)
    simp only [rotationRowCharge,he,Option.getD_some,he']
    exact (GridSplit.rotationProduct h fs).mono le_rfl
      (mul_le_mul_of_nonneg_right hl hr) (mul_le_mul_of_nonneg_right hl hm)

end HighDimensionalNeumannPolya
