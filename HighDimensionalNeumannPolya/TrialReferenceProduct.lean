module

public import HighDimensionalNeumannPolya.TrialReference

/-! Multiplication of references and the two errors of the compressed
inverse identity. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]
  {D S : ℝ} {n m : ℕ} {A B M N P X Y : H →L[ℂ] H}

namespace TrialReference

theorem pull (h : TrialReference D n S P A M) (hp : IsSelfAdjoint P) (hn : ‖P‖ ≤ 1)
    (ha : IsSelfAdjoint A) (hm : IsSelfAdjoint M) :
    TraceCap D (n+3) S (A*P-P*M) := by
  have h₀ : PowerCap D 0 1 ‖P‖ :=
    (PowerCap.unit (PowerCap.base h.fit) zero_le_one).mono (norm_nonneg _) hn
  have hadd : (A-P*M).adjoint = A-M*P := by
    change star _ = _
    rw [star_sub,star_mul,ha.star_eq,hp.star_eq,hm.star_eq]
  have he : A*P-P*M =
      (A-P*M)*P + P*((A-P*M)-(A-P*M).adjoint) - (P-P*P)*M := by
    rw [hadd]
    noncomm_ring
  rw [he]
  exact (((h.fit.right h₀).add ((h.fit.sub h.fit.adjoint).left h₀)).sub h.loss).raise (by omega)

theorem multiply (h : TrialReference D n S P A M) (k : TrialReference D n S P B N)
    (hp : IsSelfAdjoint P) (hn : ‖P‖ ≤ 1) (ha : IsSelfAdjoint A) (hm : IsSelfAdjoint M)
    (hA : PowerCap D m 1 ‖A‖) (hN : PowerCap D m 1 ‖N‖) :
    TrialReference D (m+n+4) S P (A*B) (M*N) := by
  constructor
  · rw [show A*B-P*(M*N)=A*(B-P*N)+(A*P-P*M)*N by noncomm_ring]
    exact ((k.fit.left hA).add ((h.pull hp hn ha hm).right hN)).raise (by omega)
  · rw [← mul_assoc]
    exact (h.loss.right hN).raise (by omega)

theorem side (h : TrialReference D n S P A M) (hp : IsSelfAdjoint P) (hn : ‖P‖ ≤ 1)
    (ha : IsSelfAdjoint A) (hm : IsSelfAdjoint M) {u : ℝ} (hu : PowerCap D m S u) :
    PowerCap D (max n m + 6) S (sideCost P A M u) := by
  have hv := h.pull hp hn ha hm
  have hw : TraceCap D (n+4) S (A*(1-P)) := by
    rw [show A*(1-P) = (A-P*M)-(A*P-P*M) by noncomm_ring]
    exact (h.fit.sub hv).raise (by omega)
  exact ((hu.add hv).add (hu.add hw)).raise (by omega)

end TrialReference
end HighDimensionalNeumannPolya
