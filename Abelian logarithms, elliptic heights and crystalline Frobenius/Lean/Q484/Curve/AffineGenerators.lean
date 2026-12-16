import Mathlib

namespace Q484.Curve
open MvPolynomial

theorem affine_generators (F : Type*) [Field F] {A : Type*} [CommRing A] [Algebra F A]
    [Algebra.FiniteType F A] (s : Finset A) :
    ∃ (n : ℕ) (g : Fin n → A) (R : Finset (MvPolynomial (Fin n) F)),
      (s : Set A) ⊆ Set.range g ∧ Algebra.adjoin F (Set.range g) = ⊤ ∧
      (∀ r ∈ R, aeval g r = 0) ∧
      ∀ y : Fin n → F, (∀ r ∈ R, eval y r = 0) →
        ∃ φ : A →ₐ[F] F, ∀ i, φ (g i) = y i := by
  classical
  obtain ⟨t,ht⟩ := (inferInstance : Algebra.FiniteType F A).out
  let u := s ∪ t
  let n := Fintype.card ↥u
  let e : Fin n ≃ ↥u := (Fintype.equivFin ↥u).symm
  let g := fun i : Fin n => (e i).val
  have inc : (u : Set A) ⊆ Set.range g := by
    intro x hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  have gen : Algebra.adjoin F (Set.range g) = ⊤ := by
    apply top_unique
    rw [← ht]
    exact Algebra.adjoin_mono fun x hx => inc (Finset.mem_union_right s hx)
  let p : MvPolynomial (Fin n) F →ₐ[F] A := aeval g
  have hp : Function.Surjective p := by
    have le : Algebra.adjoin F (Set.range g) ≤ p.range := by
      apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      exact ⟨X i,aeval_X g i⟩
    rw [gen] at le
    exact fun a => le (show a ∈ (⊤ : Subalgebra F A) from trivial)
  obtain ⟨R,hR⟩ := Ideal.fg_of_isNoetherianRing (RingHom.ker p.toRingHom)
  refine ⟨n,g,R,(fun x hx => inc (Finset.mem_union_left t hx)),gen,?_,?_⟩
  · intro r hr
    have h : r ∈ RingHom.ker p.toRingHom := by
      rw [← hR]
      exact Ideal.subset_span hr
    exact h
  · intro y hy
    let q : MvPolynomial (Fin n) F →ₐ[F] F := aeval y
    have h : RingHom.ker p.toRingHom ≤ RingHom.ker q.toRingHom := by
      rw [← hR]
      exact Ideal.span_le.mpr (fun r hr => hy r hr)
    let f := p.toRingHom.liftOfSurjective hp ⟨q.toRingHom,h⟩
    have hf (r) : f (p r) = q r :=
      RingHom.liftOfSurjective_comp_apply p.toRingHom hp ⟨q.toRingHom,h⟩ r
    have hc (c : F) : f (algebraMap F A c) = algebraMap F F c := by
      rw [← p.commutes c,hf,q.commutes]
    refine ⟨{ f with commutes' := hc },fun i => ?_⟩
    change f (g i) = y i
    simpa only [p,q,aeval_X] using hf (X i)

end Q484.Curve
