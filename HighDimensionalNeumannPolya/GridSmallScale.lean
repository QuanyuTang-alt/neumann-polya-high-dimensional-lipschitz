module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A choice of coordinate gap giving simultaneous decay of the
directional, second-difference and vector terms. -/

@[expose] public noncomputable section
open Filter
namespace HighDimensionalNeumannPolya

structure GridSmallScale (d : ℕ) (g z : ℝ) : Prop where
  one : 1 ≤ (d:ℝ)
  pos : 0 < g
  le : g ≤ 1
  inv : g⁻¹ ≤ d
  power : (g⁻¹)^10 = (d:ℝ)^4
  dim : (d:ℝ)⁻¹ ≤ z
  gap : g ≤ z
  axis : g⁻¹ * (d:ℝ)⁻¹ ≤ z
  shift : d * g^3 ≤ z
  vector : Real.sqrt d * g^2 ≤ z

variable {g z x : ℝ} {d : ℕ}

theorem GridSmallScale.mk_root (h : 1 ≤ x) (he : (d:ℝ) = x^10) :
    GridSmallScale d (x⁻¹^4) x⁻¹ := by
  have hx : 0 < x := zero_lt_one.trans_le h
  have hi := inv_le_one_of_one_le₀ h
  have hp (m : ℕ) (hm : m ≠ 0) : x⁻¹ ^ m ≤ x⁻¹ :=
    pow_le_of_le_one (by positivity) hi hm
  have hs : Real.sqrt d = x^5 := by
    rw [he,show x^10=(x^5)^2 by ring,Real.sqrt_sq (by positivity)]
  constructor
  · rw [he]; exact one_le_pow₀ h
  · positivity
  · exact (hp 4 (by decide)).trans hi
  · rw [he,← inv_pow,inv_inv]; exact pow_le_pow_right₀ h (by decide)
  · rw [he,← inv_pow,inv_inv]; ring
  · rw [he,← inv_pow]; exact hp _ (by decide)
  · exact hp _ (by decide)
  · rw [he,← inv_pow,inv_inv]
    exact le_trans (le_of_eq (show x^4*(x^10)⁻¹ = x⁻¹^6 by field_simp)) (hp _ (by decide))
  · rw [he]
    exact le_trans (le_of_eq (show x^10*(x⁻¹^4)^3 = x⁻¹^2 by field_simp)) (hp _ (by decide))
  · rw [hs]
    exact le_trans (le_of_eq (show x^5*(x⁻¹^4)^2 = x⁻¹^3 by field_simp)) (hp _ (by decide))

theorem exists_gridSmallScale {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, ∃ g z : ℝ, GridSmallScale d g z ∧ z ≤ δ := by
  have ht : Tendsto (fun d : ℕ => (d:ℝ) ^ ((10:ℕ)⁻¹ : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop δ⁻¹)] with d hd he
  refine ⟨_,_,GridSmallScale.mk_root hd (Real.rpow_inv_natCast_pow (Nat.cast_nonneg d)
    (by decide : (10:ℕ) ≠ 0)).symm,?_⟩
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr he |>.trans_eq (inv_inv δ)

theorem GridSmallScale.far_power (s : GridSmallScale d g z) (n : ℕ) :
    (g⁻¹)^(2*(5*n)) * ((d:ℝ)^(5*n))⁻¹ = ((d:ℝ)^n)⁻¹ := by
  have hd := zero_lt_one.trans_le s.one
  rw [← mul_assoc,show 2*5 = (10:ℕ) by decide,pow_mul,s.power,← pow_mul,
    show 5*n=4*n+n by omega,pow_add]
  field_simp

end HighDimensionalNeumannPolya
