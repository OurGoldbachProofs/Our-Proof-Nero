import Mathlib

namespace Q484.Crystal

open Polynomial

/-- The constant term of an integral equation gives a principal open on
the base where the prescribed denominator survives in every fibre. -/
theorem open_of_integral_denominator {A B k : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Algebra A B] [Field k]
    (u : B) (hu : u ≠ 0) (hi : IsIntegral A u) :
    ∃ d : A, d ≠ 0 ∧ ∀ y : B →+* k, y (algebraMap A B d) ≠ 0 → y u ≠ 0 := by
  obtain ⟨p,hp,he⟩ := hi
  have existsRel : ∃ n : ℕ, ∃ g : Polynomial A, g ≠ 0 ∧ aeval u g = 0 ∧ g.natDegree = n :=
    ⟨p.natDegree,p,hp.ne_zero,he,rfl⟩
  classical
  obtain ⟨g,hg,hgu,hgn⟩ := Nat.find_spec existsRel
  have hc : g.coeff 0 ≠ 0 := by
    intro heq
    obtain ⟨q,hq⟩ := X_dvd_iff.mpr heq
    have hqn : q ≠ 0 := by
      intro h
      exact hg (hq.trans (by rw [h,mul_zero]))
    rw [hq,map_mul,aeval_X] at hgu
    have hz := (mul_eq_zero.mp hgu).resolve_left hu
    have hle := Nat.find_min' existsRel (show ∃ f : Polynomial A,
      f ≠ 0 ∧ aeval u f = 0 ∧ f.natDegree = q.natDegree from ⟨q,hqn,hz,rfl⟩)
    rw [hq,natDegree_X_mul hqn] at hgn
    omega
  refine ⟨g.coeff 0,hc,?_⟩
  intro y hy heq
  apply hy
  have hdiv : X ∣ g - C (g.coeff 0) := X_dvd_iff.mpr (by simp)
  obtain ⟨q,hq⟩ := hdiv
  have hh := congrArg (aeval u) hq
  rw [map_sub,hgu,aeval_C,map_mul,aeval_X] at hh
  have hz := congrArg y hh
  rw [map_sub,map_zero,map_mul,heq,zero_mul,zero_sub,neg_eq_zero] at hz
  exact hz

end Q484.Crystal
