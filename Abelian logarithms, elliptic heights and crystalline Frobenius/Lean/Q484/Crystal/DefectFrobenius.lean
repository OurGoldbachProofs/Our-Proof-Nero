import Q484.Crystal.DefectBasis
import Q484.Crystal.DefectCovariance

namespace Q484.Crystal
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

variable {p : ℕ} [Fact p.Prime] {α ι G : Type} [Group G] [MulAction G α] [DecidableEq α]
    (σ : G → ℂ_[p] ≃ₐ[ℚ] ℂ_[p]) (M : α → ι → Matrix (Fin 2) (Fin 2) ℂ_[p])

/-- Naturality on the two-dimensional realization. The period index j may run through
all geometric endomorphisms, including a chosen Frobenius. The common algebraic
matrix A changes the de Rham basis for the lift at x. -/
def endoTransport : Prop :=
  ∀ (g : G) (x : α), ∃ (A : (Matrix (Fin 2) (Fin 2) (algebraicClosure ℚ ℂ_[p]))ˣ),
    ∀ j : ι, ∃ k : ι, ∀ v : Fin 2 → ℂ_[p],
      ((algebraMap (algebraicClosure ℚ ℂ_[p]) ℂ_[p]).mapMatrix A.val).mulVec
          (fun i => σ g ((M x j).mulVec v i)) =
        (M (g • x) k).mulVec
          (((algebraMap (algebraicClosure ℚ ℂ_[p]) ℂ_[p]).mapMatrix A.val).mulVec
            (fun i => σ g (v i)))

variable (act : endoTransport σ M)
include act

theorem frobenius_covariant : periodCovariant σ M := by
  intro g x j
  obtain ⟨A,ha⟩ := act g x
  obtain ⟨k,hk⟩ := ha j
  exact ⟨k,A,A,defect_basis_semilinear A (M x j) (M (g • x) k) (σ g).toRingEquiv.toRingHom hk⟩

theorem frobenius_period_trdeg (g : G) (s : Finset α) :
    Algebra.trdeg (algebraicClosure ℚ ℂ_[p])
      (periodField (algebraicClosure ℚ ℂ_[p]) (endoEntries M) (s.image (fun x => g • x))) =
    Algebra.trdeg (algebraicClosure ℚ ℂ_[p])
      (periodField (algebraicClosure ℚ ℂ_[p]) (endoEntries M) s) :=
  period_trdeg_invariant σ M (frobenius_covariant σ M act) g s

theorem frobenius_period_full
    (bounds : periodBounds (algebraicClosure ℚ ℂ_[p]) (endoEntries M))
    (s : Finset α) (hs : ¬ ∃ x : α, ∀ g : G, g • x ∈ s) :
    Algebra.trdeg (algebraicClosure ℚ ℂ_[p])
      (periodField (algebraicClosure ℚ ℂ_[p]) (endoEntries M) s) =
      ((3 * s.card : ℕ) : Cardinal) :=
  period_full_of_no_orbit _ _ bounds (frobenius_period_trdeg σ M act) s hs

end Q484.Crystal
