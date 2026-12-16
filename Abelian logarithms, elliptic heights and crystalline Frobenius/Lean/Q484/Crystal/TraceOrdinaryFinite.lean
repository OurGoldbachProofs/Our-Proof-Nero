import Q484.Crystal.TraceOrdinaryTransport

namespace Q484.Crystal
open Polynomial WeierstrassCurve

theorem trace_ordinary_finite {k L : Type*} [Field k] [Field L] [Algebra k L]
    [DecidableEq L] (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (bad : ∃ B : Set L, B.Finite ∧ ∀ (D : WeierstrassCurve L) [D.IsElliptic],
      Nat.card {x : D.toAffine.Point // p • x = 0} ≠ p → D.j ∈ B)
    (E : WeierstrassCurve L) [E.IsElliptic] (hj : Transcendental k E.j) :
    Nat.card {x : E.toAffine.Point // p • x = 0} = p := by
  obtain ⟨B,hB,hbad⟩ := bad
  have orbit (n : ℕ) (D : WeierstrassCurve L) [D.IsElliptic]
      (h : Nat.card {x : D.toAffine.Point // p • x = 0} ≠ p) :
      D.j ^ (p^n) ∈ B := by
    induction n generalizing D with
    | zero => simpa using hbad D h
    | succ n ih =>
      have t := trace_torsion_transport (curvePointEquiv D.toAffine (frobeniusEquiv L p)) p
      have a := ih (D.map (frobeniusEquiv L p).toRingHom) (fun e => h (t.symm.trans e))
      rw [WeierstrassCurve.map_j] at a
      rw [pow_succ',pow_mul]
      exact a
  by_contra h
  have inj : Function.Injective (fun n : ℕ => E.j ^ (p^n)) := by
    intro n m e
    by_contra ne
    apply hj
    refine ⟨X^(p^n) - X^(p^m), sub_ne_zero.mpr ?_, ?_⟩
    · intro eq
      apply ne
      apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
      simpa only [natDegree_X_pow] using congrArg natDegree eq
    · rw [map_sub,map_pow,map_pow,aeval_X]
      exact sub_eq_zero.mpr e
  exact (Set.infinite_range_of_injective inj)
    (hB.subset (by rintro _ ⟨n,rfl⟩; exact orbit n E h))

end Q484.Crystal
