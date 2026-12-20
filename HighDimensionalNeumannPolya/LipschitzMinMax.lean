module

public import HighDimensionalNeumannPolya.LipschitzSpectrum

/-! Identification with the zero-based min-max levels of the weak gradient
form. Both inequalities use strict counting, also at a multiple eigenvalue. -/

@[expose] public noncomputable section
open scoped ENNReal
namespace HighDimensionalNeumannPolya.LipschitzDomain
open ComplexNeumann
variable {d : ℕ} (Ω : LipschitzDomain d)

theorem variationalLevel_lt_iff (hd : 0 < d) (j : ℕ) {E : ℝ} (hE : 0 < E) :
    ComplexNeumann.variationalLevel Ω.domain j < ENNReal.ofReal E ↔ Ω.mu j < E := by
  rw [Ω.mu_lt_iff_lt_count hd j hE]
  refine ⟨fun h => ?_, ComplexNeumann.variationalLevel_lt_of_lt_count hE⟩
  obtain ⟨⟨S, hf, hdim⟩, hS⟩ := iInf_lt_iff.mp h
  have hp : ComplexNeumann.IsPositiveSubspace E S := by
    intro u hu
    have hu' : (u : ComplexNeumann.Sobolev Ω.domain) ≠ 0 := fun he => hu (Subtype.ext he)
    apply (ComplexNeumann.rayleigh_lt_iff hu' E).mp
    apply (ENNReal.ofReal_lt_ofReal_iff hE).mp
    exact (le_iSup (fun v : {v : S // v ≠ 0} =>
      ENNReal.ofReal (ComplexNeumann.rayleigh (v.val : ComplexNeumann.Sobolev Ω.domain)))
      ⟨u, hu⟩).trans_lt hS
  rw [count_eq_formIndex _ hE]
  exact lt_of_lt_of_le (b := (Module.finrank ℂ S : ℕ∞))
    (ENat.natCast_lt_natCast.mpr (by omega)) (le_sSup ⟨S, hf, rfl, hp⟩)

theorem variationalLevel_eq_mu (hd : 0 < d) (j : ℕ) :
    ComplexNeumann.variationalLevel Ω.domain j = ENNReal.ofReal (Ω.mu j) := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨x, hx, hx'⟩ := exists_between h
    have hx0 : 0 < x := zero_le.trans_lt hx
    have hxTop : x ≠ ∞ := (hx'.trans_le le_top).ne
    have he := ENNReal.toReal_pos hx0.ne' hxTop
    have hμ : Ω.mu j < x.toReal := (ENNReal.ofReal_lt_ofReal_iff he).mp
      (by rwa [ENNReal.ofReal_toReal hxTop])
    have := (Ω.variationalLevel_lt_iff hd j he).mpr hμ
    rw [ENNReal.ofReal_toReal hxTop] at this
    exact this.not_ge hx'.le
  · by_contra! h
    have hμ := ENNReal.ofReal_pos.mp (zero_le.trans_lt h)
    exact lt_irrefl _ ((Ω.variationalLevel_lt_iff hd j hμ).mp h)

end HighDimensionalNeumannPolya.LipschitzDomain
