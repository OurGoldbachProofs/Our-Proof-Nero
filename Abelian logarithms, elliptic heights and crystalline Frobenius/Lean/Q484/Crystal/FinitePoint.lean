import Mathlib

namespace Q484.Crystal

open Polynomial

/-- A point over an algebraically closed field lifts through an injective
integral extension. No finite type condition is needed on the source. -/
theorem integral_point_lift {k A B : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (i : A →ₐ[k] B) (hi : Function.Injective i) (hint : i.toRingHom.IsIntegral)
    (x : A →ₐ[k] k) : ∃ y : B →ₐ[k] k, y.comp i = x := by
  let _ := i.toRingHom.toAlgebra
  have intAB : Algebra.IsIntegral A B := ⟨hint⟩
  have hs : Function.Surjective x.toRingHom := by
    intro a
    exact ⟨algebraMap k A a, by simp⟩
  have hm : (RingHom.ker x.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ hs
  have hk : RingHom.ker (algebraMap A B) ≤ RingHom.ker x.toRingHom := by
    intro a ha
    have hz : i a = 0 := ha
    rw [hi (hz.trans (map_zero i).symm)]
    exact Ideal.zero_mem _
  obtain ⟨m, hmax, hm'⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (RingHom.ker x.toRingHom) hk
  let _ : Field (B ⧸ m) := Ideal.Quotient.field m
  let q := Ideal.Quotient.mkₐ k m
  have eq (a : A) : q (i a) = algebraMap k (B ⧸ m) (x a) := by
    have ha : a - algebraMap k A (x a) ∈ RingHom.ker x.toRingHom := by
      change x _ = 0
      simp
    rw [← hm'] at ha
    have hq : q (i (a - algebraMap k A (x a))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ha
    simpa only [map_sub, AlgHom.commutes, sub_eq_zero] using hq
  have he : q.toRingHom.comp (algebraMap A B) =
      (algebraMap k (B ⧸ m)).comp x.toRingHom := RingHom.ext eq
  have intQ : Algebra.IsIntegral k (B ⧸ m) := by
    constructor
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, hp, hb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
    refine ⟨p.map x.toRingHom, hp.map _, ?_⟩
    change (p.map x.toRingHom).eval₂ (algebraMap k (B ⧸ m)) (q.toRingHom b) = 0
    rw [eval₂_map, ← he, ← hom_eval₂, hb, map_zero]
  let φ : (B ⧸ m) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨φ.comp q, ?_⟩
  ext a
  simp [eq]

end Q484.Crystal
