module

public import HighDimensionalNeumannPolya.HilbertSchmidtIntegration
public import HighDimensionalNeumannPolya.OperatorNormTriangles
public import HighDimensionalNeumannPolya.DyadicTraceTelescope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Integration and finite telescoping in the actual Hilbert--Schmidt norm.
The derivatives need Hilbert--Schmidt bounds only on the unit interval.
No estimate of the bounded-operator norm is substituted for this norm.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace H] [CompleteSpace K]

omit [CompleteSpace H] in
theorem hilbertSchmidt_unitInterval_increment {f f' : ℝ → H →L[ℂ] K}
    (hf' : Continuous f') (hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' s) s)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ s ∈ Icc (0 : ℝ) 1,
      IsHilbertSchmidt (f' s) ∧ hilbertSchmidtNorm (f' s) ≤ C) :
    IsHilbertSchmidt (f 1 - f 0) ∧ hilbertSchmidtNorm (f 1 - f 0) ≤ C := by
  let clamp : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hcm (s : ℝ) : clamp s ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hce (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : clamp s = s := by
    simp only [clamp, min_eq_right hs.2, max_eq_right hs.1]
  have hb (s : ℝ) : hilbertSchmidtSq (f' (clamp s)) ≤ ENNReal.ofReal (C ^ 2) := by
    obtain ⟨hhs, hn⟩ := hbound (clamp s) (hcm s)
    rw [← ofReal_hilbertSchmidtNorm_sq hhs]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) hn 2)
  have hi := hilbertSchmidtSq_unitIntervalIntegral_le (hf'.comp hc) hC hb
  have he : (∫ s in (0 : ℝ)..1, f' (clamp s)) = f 1 - f 0 := by
    calc
      _ = ∫ s in (0 : ℝ)..1, f' s := by
        apply intervalIntegral.integral_congr
        intro s hs
        change f' (clamp s) = f' s
        rw [hce s (by simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hs)]
      _ = _ := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hderiv s (by
          simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hs))
        (hf'.intervalIntegrable 0 1)
  change hilbertSchmidtSq (∫ s in (0 : ℝ)..1, f' (clamp s)) ≤ ENNReal.ofReal (C ^ 2) at hi
  rw [he] at hi
  refine ⟨hi.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hn
  exact (Real.sqrt_le_sqrt hn).trans_eq (Real.sqrt_sq hC)

omit [CompleteSpace H] [CompleteSpace K] in
theorem hilbertSchmidt_sequence_sub_le_sum (g : ℕ → H →L[ℂ] K)
    (hstep : ∀ k, IsHilbertSchmidt (g (k + 1) - g k)) (n : ℕ) :
    IsHilbertSchmidt (g n - g 0) ∧
      hilbertSchmidtNorm (g n - g 0) ≤
        ∑ k ∈ Finset.range n, hilbertSchmidtNorm (g (k + 1) - g k) := by
  induction n with
  | zero => simp only [sub_self, Finset.range_zero, Finset.sum_empty]
            exact ⟨isHilbertSchmidt_zero, by simp [hilbertSchmidtNorm, hilbertSchmidtSq_zero]⟩
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have he : g (n + 1) - g 0 = (g (n + 1) - g n) + (g n - g 0) := by abel
    rw [he]
    exact ⟨(hstep n).add ih.1,
      (hilbertSchmidtNorm_add_le (hstep n) ih.1).trans (by linarith only [ih.2])⟩

omit [CompleteSpace H] [CompleteSpace K] in
theorem hilbertSchmidt_dyadic_telescope_le (g : ℝ → H →L[ℂ] K)
    {C B η R : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hη : 0 < η) (hR : 1 ≤ R)
    (hstep : ∀ k : ℕ,
      IsHilbertSchmidt (g (expandingDyadicRadius R (k + 1)) - g (expandingDyadicRadius R k)) ∧
      hilbertSchmidtNorm (g (expandingDyadicRadius R (k + 1)) - g (expandingDyadicRadius R k)) ≤
        C * Real.exp (-η * expandingDyadicRadius R k) * B)
    (n : ℕ) :
    IsHilbertSchmidt (g (expandingDyadicRadius R n) - g R) ∧
      hilbertSchmidtNorm (g (expandingDyadicRadius R n) - g R) ≤
        C * B * Real.exp (-η * R) / (1 - Real.exp (-η)) := by
  have h := hilbertSchmidt_sequence_sub_le_sum
    (fun k => g (expandingDyadicRadius R k)) (fun k => (hstep k).1) n
  simp only [expandingDyadicRadius, pow_zero, one_mul] at h
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ ∑ k ∈ Finset.range n, C * Real.exp (-η * expandingDyadicRadius R k) * B :=
      Finset.sum_le_sum (fun k _ => (hstep k).2)
    _ = C * B * ∑ k ∈ Finset.range n, Real.exp (-η * expandingDyadicRadius R k) := by
      simp only [Finset.mul_sum]
      congr 1
      funext k
      ring
    _ ≤ C * B * (Real.exp (-η * R) / (1 - Real.exp (-η))) :=
      mul_le_mul_of_nonneg_left (sum_expandingDyadic_decay_le hη hR n) (mul_nonneg hC hB)
    _ = _ := by ring

end HighDimensionalNeumannPolya
