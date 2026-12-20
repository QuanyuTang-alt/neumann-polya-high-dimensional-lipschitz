module

public import HighDimensionalNeumannPolya.PositionKernelRows
public import HighDimensionalNeumannPolya.L2Multiplier

/-!
Actual Hilbert rows under bounded multiplication, commutators and
finite sums. These operations preserve the intended integral kernels.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def multiplierCommutator (m : BoundedSymbol (Point d))
    (A : FreeL2 d →L[ℂ] FreeL2 d) : FreeL2 d →L[ℂ] FreeL2 d :=
  (m.operator volume).comp A - A.comp (m.operator volume)

def multiplierCommutatorRow (m : BoundedSymbol (Point d))
    (r : Point d → FreeL2 d) (ξ : Point d) : FreeL2 d :=
  (starRingEnd ℂ) (m.symbol ξ) • r ξ - (m.operator volume).adjoint (r ξ)

theorem multiplierCommutator_rows (m : BoundedSymbol (Point d))
    (A : FreeL2 d →L[ℂ] FreeL2 d) (r : Point d → FreeL2 d)
    (hrow : ∀ f, A f =ᵐ[volume] fun ξ => ⟪r ξ, f⟫_ℂ) (f : FreeL2 d) :
    multiplierCommutator m A f =ᵐ[volume]
      fun ξ => ⟪multiplierCommutatorRow m r ξ, f⟫_ℂ := by
  change (m.operator volume (A f) - A (m.operator volume f)) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_sub (m.operator volume (A f)) (A (m.operator volume f)),
    m.operator_coeFn volume (A f), hrow f, hrow (m.operator volume f)]
    with ξ hs hm ha hma
  rw [hs]
  change m.operator volume (A f) ξ - A (m.operator volume f) ξ = _
  rw [hm, ha, hma, multiplierCommutatorRow, inner_sub_left, inner_smul_left,
    starRingEnd_self_apply, ContinuousLinearMap.adjoint_inner_left]

theorem multiplierCommutatorRow_coeFn (m : BoundedSymbol (Point d))
    (r : Point d → FreeL2 d) (K : Point d → Point d → ℂ)
    (hK : ∀ ξ, r ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (K ξ η)) (ξ : Point d) :
    multiplierCommutatorRow m r ξ =ᵐ[volume] fun η =>
      (starRingEnd ℂ) ((m.symbol ξ - m.symbol η) * K ξ η) := by
  rw [multiplierCommutatorRow, m.adjoint_operator]
  filter_upwards [Lp.coeFn_sub ((starRingEnd ℂ) (m.symbol ξ) • r ξ)
      (m.conjugate.operator volume (r ξ)),
    Lp.coeFn_smul ((starRingEnd ℂ) (m.symbol ξ)) (r ξ),
    m.conjugate.operator_coeFn volume (r ξ), hK ξ] with η hs hc hm hk
  rw [hs]
  change ((starRingEnd ℂ) (m.symbol ξ) • r ξ) η -
    m.conjugate.operator volume (r ξ) η = _
  rw [hc, hm]
  change (starRingEnd ℂ) (m.symbol ξ) * r ξ η -
    (starRingEnd ℂ) (m.symbol η) * r ξ η = _
  rw [hk, map_mul, map_sub, sub_mul]

def multiplierSandwichRow (l r : BoundedSymbol (Point d))
    (a : Point d → FreeL2 d) (ξ : Point d) : FreeL2 d :=
  (starRingEnd ℂ) (l.symbol ξ) • (r.operator volume).adjoint (a ξ)

theorem multiplierSandwich_rows (l r : BoundedSymbol (Point d))
    (A : FreeL2 d →L[ℂ] FreeL2 d) (a : Point d → FreeL2 d)
    (hrow : ∀ f, A f =ᵐ[volume] fun ξ => ⟪a ξ, f⟫_ℂ) (f : FreeL2 d) :
    (l.operator volume).comp (A.comp (r.operator volume)) f =ᵐ[volume]
      fun ξ => ⟪multiplierSandwichRow l r a ξ, f⟫_ℂ := by
  filter_upwards [l.operator_coeFn volume (A (r.operator volume f)),
    hrow (r.operator volume f)] with ξ hl ha
  change l.operator volume (A (r.operator volume f)) ξ = _
  rw [hl, ha, multiplierSandwichRow, inner_smul_left, starRingEnd_self_apply,
    ContinuousLinearMap.adjoint_inner_left]

theorem multiplierSandwichRow_coeFn (l r : BoundedSymbol (Point d))
    (a : Point d → FreeL2 d) (K : Point d → Point d → ℂ)
    (hK : ∀ ξ, a ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (K ξ η)) (ξ : Point d) :
    multiplierSandwichRow l r a ξ =ᵐ[volume]
      fun η => (starRingEnd ℂ) (l.symbol ξ * K ξ η * r.symbol η) := by
  rw [multiplierSandwichRow, r.adjoint_operator]
  filter_upwards [Lp.coeFn_smul ((starRingEnd ℂ) (l.symbol ξ))
      (r.conjugate.operator volume (a ξ)),
    r.conjugate.operator_coeFn volume (a ξ), hK ξ] with η hs hr hk
  rw [hs]
  change (starRingEnd ℂ) (l.symbol ξ) * r.conjugate.operator volume (a ξ) η = _
  rw [hr]
  change (starRingEnd ℂ) (l.symbol ξ) *
    ((starRingEnd ℂ) (r.symbol η) * a ξ η) = _
  rw [hk, map_mul, map_mul]
  ring

theorem rows_integralKernel (A : FreeL2 d →L[ℂ] FreeL2 d)
    (a : Point d → FreeL2 d) (K : Point d → Point d → ℂ)
    (hrow : ∀ f, A f =ᵐ[volume] fun ξ => ⟪a ξ, f⟫_ℂ)
    (hK : ∀ ξ, a ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (K ξ η))
    (f : FreeL2 d) :
    A f =ᵐ[volume] fun ξ => ∫ η, K ξ η * f η := by
  apply (hrow f).trans
  exact Filter.Eventually.of_forall fun ξ => by
    dsimp only
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hK ξ] with η hk
    rw [hk]
    simp only [RCLike.inner_apply, starRingEnd_self_apply]
    exact mul_comm _ _

theorem hilbertSchmidtSq_of_rows_kernel (A : FreeL2 d →L[ℂ] FreeL2 d)
    (a : Point d → FreeL2 d) (K : Point d → Point d → ℂ)
    (hrow : ∀ f, A f =ᵐ[volume] fun ξ => ⟪a ξ, f⟫_ℂ)
    (hK : ∀ ξ, a ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (K ξ η)) :
    hilbertSchmidtSq A =
      ∫⁻ ξ : Point d, ∫⁻ η : Point d, ENNReal.ofReal (‖K ξ η‖ ^ 2) := by
  rw [hilbertSchmidtSq_eq_lintegral_rows A a hrow]
  have hn (ξ : Point d) : ENNReal.ofReal (‖a ξ‖ ^ 2) =
      ∫⁻ η : Point d, ENNReal.ofReal (‖K ξ η‖ ^ 2) := by
    rw [← integral_norm_sq, ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq _)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [hK ξ] with η hk
    rw [hk, Complex.norm_conj]
  simp_rw [hn]

theorem multiplierSandwich_hilbertSchmidtSq_eq (l r : BoundedSymbol (Point d))
    (A : FreeL2 d →L[ℂ] FreeL2 d) (a : Point d → FreeL2 d)
    (K : Point d → Point d → ℂ)
    (hrow : ∀ f, A f =ᵐ[volume] fun ξ => ⟪a ξ, f⟫_ℂ)
    (hK : ∀ ξ, a ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (K ξ η)) :
    hilbertSchmidtSq ((l.operator volume).comp (A.comp (r.operator volume))) =
      ∫⁻ ξ : Point d, ∫⁻ η : Point d,
        ENNReal.ofReal (‖l.symbol ξ * K ξ η * r.symbol η‖ ^ 2) :=
  hilbertSchmidtSq_of_rows_kernel _ (multiplierSandwichRow l r a) _
    (multiplierSandwich_rows l r A a hrow) (multiplierSandwichRow_coeFn l r a K hK)

theorem operatorSub_hilbertSchmidtSq_eq (A B : FreeL2 d →L[ℂ] FreeL2 d)
    (a b : Point d → FreeL2 d) (K L : Point d → Point d → ℂ)
    (ha : ∀ f, A f =ᵐ[volume] fun ξ => ⟪a ξ, f⟫_ℂ)
    (hb : ∀ f, B f =ᵐ[volume] fun ξ => ⟪b ξ, f⟫_ℂ)
    (hK : ∀ ξ, a ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (K ξ η))
    (hL : ∀ ξ, b ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (L ξ η)) :
    hilbertSchmidtSq (A - B) =
      ∫⁻ ξ : Point d, ∫⁻ η : Point d, ENNReal.ofReal (‖K ξ η - L ξ η‖ ^ 2) := by
  apply hilbertSchmidtSq_of_rows_kernel (A - B) (fun ξ => a ξ - b ξ) _
  · intro f
    filter_upwards [Lp.coeFn_sub (A f) (B f), ha f, hb f] with ξ hs ha hb
    change (A f - B f) ξ = _
    rw [hs]
    change A f ξ - B f ξ = _
    rw [ha, hb, inner_sub_left]
  · intro ξ
    filter_upwards [Lp.coeFn_sub (a ξ) (b ξ), hK ξ, hL ξ] with η hs hk hl
    rw [hs]
    change a ξ η - b ξ η = _
    rw [hk, hl, map_sub]

end HighDimensionalNeumannPolya
