import Q484.CrystalFull.LiftConjugatePlace
import Q484.CrystalFull.ResidueConjugate

namespace Q484.CrystalFull
open IsLocalRing

/-- Allow an arbitrary prime over p for each individual lifting theorem. -/
def AtSomePlace {K k : Type*} [Field K] [DecidableEq K] [Field k] (p : ℕ)
    (V : WeierstrassCurve k) (T : Bool × Bool → MvPolynomial Bool k) : Prop :=
  ∃ B : ValuationSubring K, CharP (ResidueField B) p ∧
    ∃ d : DecidableEq (ResidueField B), letI := d; Nonempty (MarkedReduction B V T)

theorem AtSomePlace.at_fixed_place {K k : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] [DecidableEq K] [Field k]
    {p : ℕ} {V : WeierstrassCurve k} {T : Bool × Bool → MvPolynomial Bool k}
    (h : AtSomePlace (K := K) p V T) (B : ValuationSubring K)
    [CharP (ResidueField B) p] [DecidableEq (ResidueField B)] :
    Nonempty (MarkedReduction B V T) := by
  obtain ⟨W,hp,d,⟨m⟩⟩ := h
  letI := d
  obtain ⟨g,hg⟩ := valuation_conjugate W B p
  exact m.of_conjugate_place g.toRingEquiv (fun x => (hg x).symm)

end Q484.CrystalFull
