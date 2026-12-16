import Q484.Crystal.TraceMultiplyInsep
import Q484.Crystal.TraceSurjective

namespace Q484.Crystal
open WeierstrassCurve

theorem trace_two_surjective {L : Type*} [Field L] [DecidableEq L] [Infinite L] [IsAlgClosed L]
    (p : ℕ) [Fact p.Prime] (V : Affine L) [V.IsElliptic]
    (ordinary : Nat.card {x : V.Point // p • x = 0} = p)
    (deg : TraceMultiplyDegree p V) :
    Function.Surjective (fun x : V.Point => (2 : ℕ) • x) := by
  classical
  obtain ⟨A⟩ := trace_atlas V
  let m : V.Point →+ V.Point :=
    { toFun := fun x => (2 : ℕ) • x
      map_zero' := smul_zero 2
      map_add' := fun x y => smul_add 2 x y }
  have hm : ∀ x, m x = (2 : ℕ) • x := fun _ => rfl
  have hc : Nat.card m.ker ≠ 0 := by
    by_cases h : p ∣ 2
    · have hp := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h
      subst p
      exact ordinary.trans_ne (by decide)
    · exact ((deg A 2 (by decide) m hm).1 h).trans_ne (by decide)
  haveI : Finite m.ker := Nat.finite_of_card_ne_zero hc
  obtain ⟨f,ev⟩ := trace_multiply_eval A 2 m hm
  exact trace_surjective A A m f ev

end Q484.Crystal
