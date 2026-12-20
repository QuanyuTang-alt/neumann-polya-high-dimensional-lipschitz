module

public import HighDimensionalNeumannPolya.OriginalQuantumTraceLogGrowth
public import Mathlib.Topology.Compactness.Compact

/-!
A finite cover makes local upper trace bounds uniform on a compact
real parameter support. The constants and the height neighborhood are
uniform in that real parameter; no dimension-uniform claim is made.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace HighDimensionalNeumannPolya

theorem compact_upper_log_bounds {f : ℂ → ℂ} {S : Set ℂ} {K : Set ℝ}
    (hK : IsCompact K)
    (hlocal : ∀ s ∈ K, ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
      ∀ᶠ w in 𝓝 (s : ℂ), w ∈ S → 0 < w.im →
        ‖f w‖ ≤ C * (1 + |Real.log w.im|) ∧ |(f w).im| ≤ M) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ᶠ u : ℝ in 𝓝 0, ∀ s ∈ K,
      (s : ℂ) + Complex.I * u ∈ S → 0 < u →
        ‖f ((s : ℂ) + Complex.I * u)‖ ≤ C * (1 + |Real.log u|) ∧
          |(f ((s : ℂ) + Complex.I * u)).im| ≤ M := by
  classical
  choose C M hC hM hb using fun s : K => hlocal s s.property
  let E (s : K) : Set ℂ := {w | w ∈ S → 0 < w.im →
    ‖f w‖ ≤ C s * (1 + |Real.log w.im|) ∧ |(f w).im| ≤ M s}
  let U (s : K) : Set ℂ := interior (E s)
  have hUs (s : K) : (s.val : ℂ) ∈ U s :=
    mem_interior_iff_mem_nhds.mpr (hb s)
  have himage : IsCompact (Complex.ofReal '' K) :=
    hK.image Complex.continuous_ofReal
  obtain ⟨T, hcover⟩ := himage.elim_finite_subcover U
    (fun _ => isOpen_interior) (by
      rintro _ ⟨s, hs, rfl⟩
      exact mem_iUnion.mpr ⟨⟨s, hs⟩, hUs ⟨s, hs⟩⟩)
  let V : Set ℂ := ⋃ s ∈ T, U s
  have hV : IsOpen V := isOpen_biUnion fun _ _ => isOpen_interior
  have hevent : ∀ᶠ u : ℝ in 𝓝 0, ∀ s ∈ K, (s : ℂ) + Complex.I * u ∈ V := by
    apply hK.eventually_forall_of_forall_eventually
    intro s hs
    have hg : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ) + Complex.I * p.1) := by
      fun_prop
    have hbase : (s : ℂ) + Complex.I * ((0 : ℝ) : ℂ) ∈ V := by
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
        hcover (mem_image_of_mem Complex.ofReal hs)
    exact (hg.tendsto (0, s)).eventually (hV.mem_nhds hbase)
  let C₀ := (∑ s ∈ T, C s) + 1
  let M₀ := (∑ s ∈ T, M s) + 1
  have hCsum : 0 ≤ ∑ s ∈ T, C s := Finset.sum_nonneg fun s _ => (hC s).le
  have hMsum : 0 ≤ ∑ s ∈ T, M s := Finset.sum_nonneg fun s _ => (hM s).le
  refine ⟨C₀, M₀, by dsimp only [C₀]; positivity,
    by dsimp only [M₀]; positivity, ?_⟩
  filter_upwards [hevent] with u hu
  intro s hs hS hup
  obtain ⟨t, ht, hmem⟩ := mem_iUnion₂.mp (hu s hs)
  have hh := (interior_subset hmem) hS (by simpa using hup)
  have hCt : C t ≤ C₀ :=
    (Finset.single_le_sum (fun t _ => (hC t).le) ht).trans (le_add_of_nonneg_right zero_le_one)
  have hMt : M t ≤ M₀ :=
    (Finset.single_le_sum (fun t _ => (hM t).le) ht).trans (le_add_of_nonneg_right zero_le_one)
  constructor
  · have hh' : ‖f ((s : ℂ) + Complex.I * u)‖ ≤ C t * (1 + |Real.log u|) := by
      simpa using hh.1
    exact hh'.trans (mul_le_mul_of_nonneg_right hCt (by positivity))
  · exact hh.2.trans hMt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem compact_nuclear_traceLog_bounds
    {A : ℂ → TraceOperator H H} {S : Set ℂ} {K : Set ℝ} {Λ : ℝ}
    (hK : IsCompact K) (hlocal : ∀ s ∈ K, HasLocalUpperTraceLogBounds A S s Λ) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ᶠ u : ℝ in 𝓝 0, ∀ s ∈ K,
      (s : ℂ) + Complex.I * u ∈ S → 0 < u →
        ‖operatorTrace (TraceOperator.spectralLog (A ((s : ℂ) + Complex.I * u)) Λ).operator‖ ≤
          C * (1 + |Real.log u|) ∧
        |(operatorTrace (TraceOperator.spectralLog
          (A ((s : ℂ) + Complex.I * u)) Λ).operator).im| ≤ M :=
  compact_upper_log_bounds hK hlocal

end HighDimensionalNeumannPolya
