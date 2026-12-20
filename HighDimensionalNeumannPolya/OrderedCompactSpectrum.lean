/-
Adapted from Quanyu Tang and Zuoqin Wang,
polya-neumann-simply-connected-formalization-Palomar-version-v2,
9cc94306a4d35e1cfaca22ae4cd6aab36198fb2a, Apache-2.0.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Tactic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Ordered spectrum of the genuine Neumann resolvent

Ordered values of a compact positive operator via orthonormal families of
actual eigenvectors. The Fredholm step now uses mathlib directly.
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace HighDimensionalNeumannPolya.CompactSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem exists_eigenvector_of_mem_spectrum {T : H →L[ℂ] H} (hT : IsCompactOperator T)
    {k : ℂ} (hk : k ∈ spectrum ℂ T) (hk0 : k ≠ 0) :
    ∃ v : H, v ≠ 0 ∧ T v = k • v := by
  obtain ⟨x, hx, hx0⟩ := ((hT.hasEigenvalue_iff_mem_spectrum hk0).mpr hk).exists_hasEigenvector
  exact ⟨x, hx0, Module.End.mem_eigenspace_iff.mp hx⟩

/-- A nonzero compact positive complex operator attains its norm at a unit
eigenvector. Positivity rules out a negative extremal eigenvalue. -/
theorem exists_top_eigenvector {T : H →L[ℂ] H} (hT : IsCompactOperator T)
    (hP : T.IsPositive) (hT0 : T ≠ 0) :
    ∃ x : H, ‖x‖ = 1 ∧ T x = (‖T‖ : ℂ) • x ∧
      ∀ y : H, (⟪T y, y⟫_ℂ).re ≤ ‖T‖ * ‖y‖ ^ 2 := by
  have : Nontrivial H := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    let : Subsingleton H := h
    exact hT0 (ContinuousLinearMap.ext fun x => Subsingleton.elim _ _)
  obtain ⟨k, hk, hkn⟩ := spectrum.exists_nnNorm_eq_spectralRadius T
  have hRadius : spectralRadius ℂ T = (‖T‖₊ : ENNReal) :=
    hP.isSelfAdjoint.spectralRadius_eq_nnNorm
  have hknNN : ‖k‖₊ = ‖T‖₊ := ENNReal.coe_inj.mp (hkn.trans hRadius)
  have hkn' : ‖k‖ = ‖T‖ := congrArg NNReal.toReal hknNN
  have hk0 : k ≠ 0 := by
    intro hk0
    rw [hk0, norm_zero, eq_comm, norm_eq_zero] at hkn'
    exact hT0 hkn'
  obtain ⟨v, hv0, hv⟩ := exists_eigenvector_of_mem_spectrum hT hk hk0
  have hkreal : k = (k.re : ℂ) := hP.isSelfAdjoint.mem_spectrum_eq_re hk
  have hkpos : 0 ≤ k.re := by
    have hp := hP.re_inner_nonneg_left v
    rw [hv, inner_smul_left, hkreal, inner_self_eq_norm_sq_to_K] at hp
    have hp' : 0 ≤ k.re * ‖v‖ ^ 2 := by
      simpa [RCLike.re_eq_complex_re, pow_two, Complex.mul_re] using hp
    exact nonneg_of_mul_nonneg_left hp' (sq_pos_of_pos (norm_pos_iff.mpr hv0))
  have hkeq : k = (‖T‖ : ℂ) := by
    rw [hkreal] at hkn'
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hkpos] at hkn'
    rw [hkreal, hkn']
  let x : H := (‖v‖⁻¹ : ℂ) • v
  refine ⟨x, ?_, ?_, fun y => ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  · dsimp [x]
    rw [map_smul, hv, hkeq]
    exact smul_comm _ _ _
  · calc
      (⟪T y, y⟫_ℂ).re ≤ ‖T y‖ * ‖y‖ := re_inner_le_norm (𝕜 := ℂ) (T y) y
      _ ≤ ‖T‖ * ‖y‖ * ‖y‖ := by gcongr; exact T.le_opNorm _
      _ = ‖T‖ * ‖y‖ ^ 2 := by ring

omit [CompleteSpace H] in
theorem exists_nonzero_orthogonal (hInfinite : ¬ Module.Finite ℂ H)
    (e : ℕ → H) (n : ℕ) :
    ∃ x : H, x ≠ 0 ∧ ∀ i < n, ⟪e i, x⟫_ℂ = 0 := by
  let coordinates : H →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun x i => ⟪e i, x⟫_ℂ
      map_add' := by intro x y; ext i; simp [inner_add_right]
      map_smul' := by intro c x; ext i; simp [inner_smul_right] }
  have hker : LinearMap.ker coordinates ≠ ⊥ := by
    intro hker
    exact hInfinite
      (FiniteDimensional.of_injective coordinates (LinearMap.ker_eq_bot.mp hker))
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨x, hx0, fun i hi => ?_⟩
  have h := congrFun (LinearMap.mem_ker.mp hx) (⟨i, hi⟩ : Fin n)
  exact h

/-- Successive actual eigenpairs, with maximality on the preceding orthogonal
complement. Dimensions are complex dimensions throughout. -/
structure PositiveEigenFamily (T : H →L[ℂ] H) (n : ℕ) where
  vectors : ℕ → H
  values : ℕ → ℝ
  orthogonal : ∀ i < n, ∀ l < n,
    ⟪vectors i, vectors l⟫_ℂ = if i = l then 1 else 0
  eigenvector : ∀ i < n, T (vectors i) = (values i : ℂ) • vectors i
  positive : ∀ i < n, 0 < values i
  maximal : ∀ i < n, ∀ x,
    (∀ l < i, ⟪vectors l, x⟫_ℂ = 0) →
      (⟪T x, x⟫_ℂ).re ≤ values i * ‖x‖ ^ 2

namespace PositiveEigenFamily

variable {T : H →L[ℂ] H} {n : ℕ}

omit [CompleteSpace H] in
theorem norm_sq_eq_one (f : PositiveEigenFamily T n) {i : ℕ} (hi : i < n) :
    ‖f.vectors i‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (f.orthogonal i hi i hi)
  simpa [inner_self_eq_norm_sq_to_K, pow_two, Complex.mul_re] using h

omit [CompleteSpace H] in
theorem orthonormal (f : PositiveEigenFamily T n) :
    Orthonormal ℂ (fun i : Fin n => f.vectors i) := by
  rw [orthonormal_iff_ite]
  intro i l
  simpa only [Fin.ext_iff] using f.orthogonal i i.isLt l l.isLt

omit [CompleteSpace H] in
theorem value_le (f : PositiveEigenFamily T n) {i j : ℕ}
    (hi : i < n) (hj : j < n) (hij : i ≤ j) : f.values j ≤ f.values i := by
  have h := f.maximal i hi (f.vectors j) (fun l hl => by
    rw [f.orthogonal l (hl.trans hi) j hj, ite_eq_right (lt_of_lt_of_le hl hij).ne])
  rw [f.eigenvector j hj, inner_smul_left, f.orthogonal j hj j hj, ite_eq_left rfl,
    f.norm_sq_eq_one hj] at h
  simpa using h

end PositiveEigenFamily

/-- Strict positivity and infinite complex dimension ensure the successive
construction never stops. -/
theorem exists_positive_eigenfamily {T : H →L[ℂ] H}
    (hCompact : IsCompactOperator T) (hP : T.IsPositive)
    (hStrict : ∀ x : H, x ≠ 0 → 0 < (⟪T x, x⟫_ℂ).re)
    (hInfinite : ¬ Module.Finite ℂ H) (n : ℕ) :
    Nonempty (PositiveEigenFamily T n) := by
  classical
  induction n with
  | zero =>
    exact ⟨{ vectors := fun _ => 0
             values := fun _ => 0
             orthogonal := by simp
             eigenvector := by simp
             positive := by simp
             maximal := by simp }⟩
  | succ n ih =>
    obtain ⟨f⟩ := ih
    let Q : H →L[ℂ] H := 1 - ∑ l ∈ Finset.range n,
      (innerSL ℂ (f.vectors l)).smulRight (f.vectors l)
    have hQapp : ∀ x, Q x = x - ∑ l ∈ Finset.range n,
        ⟪f.vectors l, x⟫_ℂ • f.vectors l := by
      intro x
      simp [Q]
    have hQorth : ∀ x, ∀ k < n, ⟪f.vectors k, Q x⟫_ℂ = 0 := by
      intro x k hk
      rw [hQapp, inner_sub_right, inner_sum]
      simp_rw [inner_smul_right]
      rw [Finset.sum_eq_single k]
      · rw [f.orthogonal k hk k hk]; simp
      · intro l hl hlk
        rw [f.orthogonal k hk l (Finset.mem_range.mp hl), ite_eq_right (Ne.symm hlk), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    have hQfix : ∀ x, (∀ l < n, ⟪f.vectors l, x⟫_ℂ = 0) → Q x = x := by
      intro x hx
      rw [hQapp, Finset.sum_eq_zero (fun l hl => by
        rw [hx l (Finset.mem_range.mp hl), zero_smul]), sub_zero]
    have hTe : ∀ x, ∀ k < n, ⟪f.vectors k, T (Q x)⟫_ℂ = 0 := by
      intro x k hk
      calc
        ⟪f.vectors k, T (Q x)⟫_ℂ = ⟪T (f.vectors k), Q x⟫_ℂ :=
          (hP.inner_left_eq_inner_right _ _).symm
        _ = 0 := by rw [f.eigenvector k hk, inner_smul_left, hQorth x k hk, mul_zero]
    let T' : H →L[ℂ] H := T.comp Q
    have hsub : ∀ y, y - Q y = ∑ l ∈ Finset.range n,
        ⟪f.vectors l, y⟫_ℂ • f.vectors l := by
      intro y; rw [hQapp]; abel
    have hperp : ∀ x y, ⟪T (Q x), y - Q y⟫_ℂ = 0 := by
      intro x y
      rw [hsub, inner_sum]
      apply Finset.sum_eq_zero
      intro l hl
      rw [inner_smul_right, (inner_eq_zero_symm).mpr (hTe x l (Finset.mem_range.mp hl)),
        mul_zero]
    have hTq : ∀ x y, ⟪T' x, y⟫_ℂ = ⟪T (Q x), Q y⟫_ℂ := by
      intro x y
      have hy : y = Q y + (y - Q y) := by abel
      change ⟪T (Q x), y⟫_ℂ = _
      conv_lhs => rw [hy]
      rw [inner_add_right, hperp, add_zero]
    have hSym' : T'.IsSymmetric := by
      intro x y
      calc
        ⟪T' x, y⟫_ℂ = ⟪T (Q x), Q y⟫_ℂ := hTq x y
        _ = ⟪Q x, T (Q y)⟫_ℂ := hP.isSymmetric _ _
        _ = ⟪x, T' y⟫_ℂ := by
          rw [← inner_conj_symm x (T' y), hTq y x, inner_conj_symm]
    have hP' : T'.IsPositive := ⟨hSym', fun x => by
      change 0 ≤ (⟪T' x, x⟫_ℂ).re
      rw [hTq]
      exact hP.re_inner_nonneg_left _⟩
    have hCompact' : IsCompactOperator T' := hCompact.comp_clm Q
    obtain ⟨y, hy0, hy⟩ := exists_nonzero_orthogonal hInfinite f.vectors n
    have hT'0 : T' ≠ 0 := by
      intro hz
      have hTy : T' y = T y := by dsimp [T']; rw [hQfix y hy]
      have hTy0 : T y = 0 := by rw [← hTy, hz]; rfl
      have h := hStrict y hy0
      rw [hTy0, inner_zero_left, Complex.zero_re] at h
      exact lt_irrefl 0 h
    obtain ⟨x, hx1, hTx, hmax⟩ := exists_top_eigenvector hCompact' hP' hT'0
    have hM : 0 < ‖T'‖ := norm_pos_iff.mpr hT'0
    have hxperp : ∀ k < n, ⟪f.vectors k, x⟫_ℂ = 0 := by
      intro k hk
      have hx : x = ((‖T'‖ : ℂ)⁻¹) • T' x := by
        rw [hTx, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hM.ne'), one_smul]
      rw [hx, inner_smul_right]
      change (‖T'‖ : ℂ)⁻¹ * ⟪f.vectors k, T (Q x)⟫_ℂ = 0
      rw [hTe x k hk, mul_zero]
    have hQx : Q x = x := hQfix x hxperp
    refine ⟨{ vectors := Function.update f.vectors n x
              values := Function.update f.values n ‖T'‖
              orthogonal := ?_
              eigenvector := ?_
              positive := ?_
              maximal := ?_ }⟩
    · intro i hi l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl' | rfl
      · rw [Function.update_of_ne hi'.ne, Function.update_of_ne hl'.ne]
        exact f.orthogonal i hi' l hl'
      · rw [Function.update_of_ne hi'.ne, Function.update_self, hxperp i hi', ite_eq_right hi'.ne]
      · rw [Function.update_self, Function.update_of_ne hl'.ne, ← inner_conj_symm,
          hxperp l hl', map_zero, ite_eq_right hl'.ne']
      · rw [Function.update_self, inner_self_eq_norm_sq_to_K, hx1]
        simp
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · rw [Function.update_of_ne hi'.ne, Function.update_of_ne hi'.ne]
        exact f.eigenvector i hi'
      · rw [Function.update_self, Function.update_self]
        simpa only [T', ContinuousLinearMap.comp_apply, hQx] using hTx
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · rw [Function.update_of_ne hi'.ne]; exact f.positive i hi'
      · rw [Function.update_self]; exact hM
    · intro i hi z hz
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hEq
      · rw [Function.update_of_ne hi'.ne]
        exact f.maximal i hi' z fun l hl => by
          have h := hz l hl
          rwa [Function.update_of_ne (hl.trans hi').ne] at h
      · subst i
        rw [Function.update_self]
        have hz' : ∀ l < n, ⟪f.vectors l, z⟫_ℂ = 0 := fun l hl => by
          have h := hz l hl
          rwa [Function.update_of_ne hl.ne] at h
        simpa only [T', ContinuousLinearMap.comp_apply, hQfix z hz'] using hmax z

/-- Actual orthonormal eigenvectors above a positive threshold. -/
def SpectralThreshold (T : H →L[ℂ] H) (j : ℕ) : Set ℝ :=
  {s | 0 < s ∧ ∃ e : Fin j → H, Orthonormal ℂ e ∧
    ∃ ν : Fin j → ℝ, ∀ i, T (e i) = (ν i : ℂ) • e i ∧ s ≤ ν i}

def spectralEigenvalue (T : H →L[ℂ] H) (j : ℕ) : ℝ :=
  sSup (SpectralThreshold T j)

omit [CompleteSpace H] in
theorem norm_sq_sum_orthonormal {n : ℕ} {e : Fin n → H} (he : Orthonormal ℂ e)
    (c : Fin n → ℂ) : ‖∑ i, c i • e i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  have h := congrArg Complex.re (he.inner_sum c c Finset.univ)
  simpa [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    pow_two, Complex.mul_re] using h

omit [CompleteSpace H] in
theorem quadratic_sum_eigenvectors {T : H →L[ℂ] H} {n : ℕ}
    {e : Fin n → H} (he : Orthonormal ℂ e) (ν : Fin n → ℝ)
    (hEigen : ∀ i, T (e i) = (ν i : ℂ) • e i) (c : Fin n → ℂ) :
    (⟪T (∑ i, c i • e i), ∑ i, c i • e i⟫_ℂ).re = ∑ i, ν i * ‖c i‖ ^ 2 := by
  have h : ⟪T (∑ i, c i • e i), ∑ i, c i • e i⟫_ℂ =
      ∑ i, ((ν i * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_sum, sum_inner]
    simp_rw [map_smul, hEigen, smul_smul, inner_smul_left, he.inner_right_fintype c]
    apply Finset.sum_congr rfl
    intro i _
    calc
      conj (c i * (ν i : ℂ)) * c i = (ν i : ℂ) * (conj (c i) * c i) := by
        rw [map_mul, Complex.conj_ofReal]; ring
      _ = ((ν i * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  rw [h, Complex.re_sum]
  simp [pow_two, Complex.mul_re]

omit [CompleteSpace H] in
theorem quadratic_lower_on_eigenspan {T : H →L[ℂ] H} {n : ℕ}
    {e : Fin n → H} (he : Orthonormal ℂ e) (ν : Fin n → ℝ)
    (hEigen : ∀ i, T (e i) = (ν i : ℂ) • e i) {s : ℝ} (hs : ∀ i, s ≤ ν i)
    {x : H} (hx : x ∈ Submodule.span ℂ (Set.range e)) :
    s * ‖x‖ ^ 2 ≤ (⟪T x, x⟫_ℂ).re := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  rw [← hc, norm_sq_sum_orthonormal he c, quadratic_sum_eigenvectors he ν hEigen c,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hs i) (sq_nonneg _)

namespace PositiveEigenFamily

variable {T : H →L[ℂ] H} {j : ℕ}

omit [CompleteSpace H] in
theorem threshold_le_last (f : PositiveEigenFamily T j) (hj : 0 < j)
    {s : ℝ} (hs : s ∈ SpectralThreshold T j) : s ≤ f.values (j - 1) := by
  obtain ⟨_, e, he, ν, hν⟩ := hs
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range e)
  have hWdim : Module.finrank ℂ W = j := by
    rw [finrank_span_eq_card he.linearIndependent, Fintype.card_fin]
  let : Module.Finite ℂ W := Module.finite_of_finrank_pos (by rw [hWdim]; exact hj)
  let coordinates : W →ₗ[ℂ] (Fin (j - 1) → ℂ) :=
    { toFun := fun x i => ⟪f.vectors i, (x : H)⟫_ℂ
      map_add' := by intro x y; ext i; simp [inner_add_right]
      map_smul' := by intro c x; ext i; simp [inner_smul_right] }
  have hker : LinearMap.ker coordinates ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [hWdim]; omega)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hx0' : (x : H) ≠ 0 := fun h => hx0 (Subtype.ext h)
  have hxorth : ∀ l < j - 1, ⟪f.vectors l, (x : H)⟫_ℂ = 0 := by
    intro l hl
    have h := congrFun (LinearMap.mem_ker.mp hx) (⟨l, hl⟩ : Fin (j - 1))
    exact h
  have hLower : s * ‖(x : H)‖ ^ 2 ≤ (⟪T (x : H), (x : H)⟫_ℂ).re :=
    quadratic_lower_on_eigenspan he ν (fun i => (hν i).1) (fun i => (hν i).2) x.property
  have hUpper := f.maximal (j - 1) (by omega) (x : H) hxorth
  exact le_of_mul_le_mul_right (hLower.trans hUpper) (sq_pos_of_pos (norm_pos_iff.mpr hx0'))

omit [CompleteSpace H] in
theorem last_mem_threshold (f : PositiveEigenFamily T j) (hj : 0 < j) :
    f.values (j - 1) ∈ SpectralThreshold T j := by
  refine ⟨f.positive (j - 1) (by omega), (fun i : Fin j => f.vectors i), f.orthonormal,
    (fun i : Fin j => f.values i), fun i => ⟨f.eigenvector i i.isLt, ?_⟩⟩
  exact f.value_le i.isLt (by omega) (by omega)

omit [CompleteSpace H] in
theorem spectralEigenvalue_eq_last (f : PositiveEigenFamily T j) (hj : 0 < j) :
    spectralEigenvalue T j = f.values (j - 1) := by
  apply le_antisymm
  · exact csSup_le ⟨_, f.last_mem_threshold hj⟩ (fun s hs => f.threshold_le_last hj hs)
  · exact le_csSup ⟨f.values (j - 1), fun s hs => f.threshold_le_last hj hs⟩
      (f.last_mem_threshold hj)

omit [CompleteSpace H] in
theorem spectralEigenvalue_at_index {n : ℕ} (f : PositiveEigenFamily T n)
    {i : ℕ} (hi : i < n) : spectralEigenvalue T (i + 1) = f.values i := by
  let g : PositiveEigenFamily T (i + 1) :=
    { vectors := f.vectors
      values := f.values
      orthogonal := fun k hk l hl => f.orthogonal k (by omega) l (by omega)
      eigenvector := fun k hk => f.eigenvector k (by omega)
      positive := fun k hk => f.positive k (by omega)
      maximal := fun k hk x hx => f.maximal k (by omega) x hx }
  simpa only [Nat.add_sub_cancel, g] using g.spectralEigenvalue_eq_last (by omega)

end PositiveEigenFamily

theorem spectralEigenvalue_pos {T : H →L[ℂ] H}
    (hCompact : IsCompactOperator T) (hP : T.IsPositive)
    (hStrict : ∀ x : H, x ≠ 0 → 0 < (⟪T x, x⟫_ℂ).re)
    (hInfinite : ¬ Module.Finite ℂ H) {j : ℕ} (hj : 0 < j) :
    0 < spectralEigenvalue T j := by
  obtain ⟨f⟩ := exists_positive_eigenfamily hCompact hP hStrict hInfinite j
  rw [f.spectralEigenvalue_eq_last hj]
  exact f.positive (j - 1) (by omega)

omit [CompleteSpace H] in
/-- Compactness bounds the size of complex orthonormal families in a fixed set. -/
theorem orthonormal_card_bound_of_compact {K : Set H} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ {j : ℕ} {e : Fin j → H}, Orthonormal ℂ e →
      (∀ i, e i ∈ K) → j ≤ N := by
  classical
  obtain ⟨t, _, ht, hcover⟩ := hK.finite_cover_balls (by norm_num : (0 : ℝ) < 1 / 2)
  let : Fintype t := ht.fintype
  refine ⟨Fintype.card t, ?_⟩
  intro j e he heK
  have hcenter : ∀ i : Fin j, ∃ y : t, dist (e i) (y : H) < 1 / 2 := by
    intro i
    obtain ⟨y, hy, hball⟩ := Set.mem_iUnion₂.mp (hcover (heK i))
    exact ⟨⟨y, hy⟩, Metric.mem_ball.mp hball⟩
  choose g hg using hcenter
  have hgInjective : Function.Injective g := by
    intro i l hil
    by_contra hne
    have hleft := hg i
    have hright : dist (g i : H) (e l) < 1 / 2 := by
      rw [hil, dist_comm]
      exact hg l
    have hdist : dist (e i) (e l) < 1 := by
      have htriangle := dist_triangle (e i) (g i : H) (e l)
      linarith
    have hsquared : dist (e i) (e l) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), he.norm_eq_one i,
        he.norm_eq_one l, he.inner_eq_zero hne]
      norm_num
    nlinarith [(dist_nonneg : 0 ≤ dist (e i) (e l))]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hgInjective

omit [CompleteSpace H] in
/-- Only finitely many complex orthogonal eigenvectors can lie above a positive threshold. -/
theorem spectralThreshold_card_bound {T : H →L[ℂ] H}
    (hCompact : IsCompactOperator T) {s : ℝ} (hs : 0 < s) :
    ∃ N : ℕ, ∀ j : ℕ, s ∈ SpectralThreshold T j → j ≤ N := by
  classical
  obtain ⟨K, hK, hTK⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := T.toLinearMap) hCompact (1 / s)
  obtain ⟨N, hN⟩ := orthonormal_card_bound_of_compact hK
  refine ⟨N, ?_⟩
  intro j hj
  obtain ⟨_, e, he, ν, hν⟩ := hj
  apply hN he
  intro i
  have hνPos : 0 < ν i := hs.trans_le (hν i).2
  apply hTK
  refine ⟨((ν i)⁻¹ : ℂ) • e i, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hνPos, he.norm_eq_one i, mul_one]
    simpa only [one_div] using one_div_le_one_div_of_le hs (hν i).2
  · change T (((ν i)⁻¹ : ℂ) • e i) = e i
    rw [map_smul, (hν i).1, smul_smul]
    have hν0 : (ν i : ℂ) ≠ 0 := by exact_mod_cast hνPos.ne'
    rw [inv_mul_cancel₀ hν0, one_smul]

/-- The independently ordered resolvent eigenvalues tend to zero. -/
theorem eventually_spectralEigenvalue_lt {T : H →L[ℂ] H}
    (hCompact : IsCompactOperator T) (hP : T.IsPositive)
    (hStrict : ∀ x : H, x ≠ 0 → 0 < (⟪T x, x⟫_ℂ).re)
    (hInfinite : ¬ Module.Finite ℂ H) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ j : ℕ in atTop, spectralEigenvalue T j < s := by
  obtain ⟨N, hN⟩ := spectralThreshold_card_bound hCompact hs
  refine eventually_atTop.2 ⟨N + 1, ?_⟩
  intro j hj
  obtain ⟨f⟩ := exists_positive_eigenfamily hCompact hP hStrict hInfinite j
  have hjPos : 0 < j := by omega
  by_contra hlt
  have hsLast : s ≤ f.values (j - 1) := by
    have hle := le_of_not_gt hlt
    rwa [f.spectralEigenvalue_eq_last hjPos] at hle
  have hsThreshold : s ∈ SpectralThreshold T j := by
    obtain ⟨_, e, he, ν, hν⟩ := f.last_mem_threshold hjPos
    exact ⟨hs, e, he, ν, fun i => ⟨(hν i).1, hsLast.trans (hν i).2⟩⟩
  have := hN j hsThreshold
  omega

theorem spectralEigenvalue_tendsto_zero {T : H →L[ℂ] H}
    (hCompact : IsCompactOperator T) (hP : T.IsPositive)
    (hStrict : ∀ x : H, x ≠ 0 → 0 < (⟪T x, x⟫_ℂ).re)
    (hInfinite : ¬ Module.Finite ℂ H) :
    Tendsto (spectralEigenvalue T) atTop (𝓝 (0 : ℝ)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
    exact ha.trans (spectralEigenvalue_pos hCompact hP hStrict hInfinite (by omega))
  · intro b hb
    exact eventually_spectralEigenvalue_lt hCompact hP hStrict hInfinite hb

/-- Actual positive eigenvectors of the compact operator, including every eigenspace. -/
def positiveEigenvectors (T : H →L[ℂ] H) : Set H :=
  {u | ∃ eigenCoefficient : ℝ, 0 < eigenCoefficient ∧ T u = (eigenCoefficient : ℂ) • u}

theorem eq_zero_of_orthogonal_to_positive_eigenvectors {T : H →L[ℂ] H}
    (hCompact : IsCompactOperator T) (hP : T.IsPositive)
    (hStrict : ∀ x : H, x ≠ 0 → 0 < (⟪T x, x⟫_ℂ).re)
    (hInfinite : ¬ Module.Finite ℂ H) {x : H}
    (hx : ∀ v ∈ positiveEigenvectors T, ⟪v, x⟫_ℂ = 0) : x = 0 := by
  by_contra hx0
  have hq : 0 < (⟪T x, x⟫_ℂ).re := hStrict x hx0
  have hnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  let s : ℝ := (⟪T x, x⟫_ℂ).re / (2 * ‖x‖ ^ 2)
  have hs : 0 < s := div_pos hq (mul_pos (by norm_num) hnorm)
  obtain ⟨n, hn, hnPos⟩ := ((eventually_spectralEigenvalue_lt
    hCompact hP hStrict hInfinite hs).and (eventually_ge_atTop (1 : ℕ))).exists
  obtain ⟨f⟩ := exists_positive_eigenfamily hCompact hP hStrict hInfinite n
  have horth : ∀ i < n - 1, ⟪f.vectors i, x⟫_ℂ = 0 := by
    intro i hi
    exact hx _ ⟨f.values i, f.positive i (by omega), f.eigenvector i (by omega)⟩
  have hbound := f.maximal (n - 1) (by omega) x horth
  have hn' : f.values (n - 1) < s := by
    rwa [f.spectralEigenvalue_eq_last (by omega)] at hn
  have hsEq : s * (2 * ‖x‖ ^ 2) = (⟪T x, x⟫_ℂ).re :=
    div_mul_cancel₀ _ (mul_pos (by norm_num) hnorm).ne'
  have hstrictBound := mul_lt_mul_of_pos_right hn' hnorm
  nlinarith

/-- The genuine compact eigenvectors are complete in the complex Hilbert space. -/
theorem dense_span_positiveEigenvectors {T : H →L[ℂ] H}
    (hCompact : IsCompactOperator T) (hP : T.IsPositive)
    (hStrict : ∀ x : H, x ≠ 0 → 0 < (⟪T x, x⟫_ℂ).re)
    (hInfinite : ¬ Module.Finite ℂ H) :
    Dense (Submodule.span ℂ (positiveEigenvectors T) : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  rw [Submodule.eq_bot_iff]
  intro x hx
  exact eq_zero_of_orthogonal_to_positive_eigenvectors hCompact hP hStrict hInfinite
    fun v hv => Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hv) hx

end HighDimensionalNeumannPolya.CompactSpectral

end
