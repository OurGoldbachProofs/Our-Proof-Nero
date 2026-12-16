import Q484.Curve.AffineGenerators
import Q484.Geometry.KernelContinuity

namespace Q484.Curve
open Q484.Geometry MvPolynomial
variable (F : Type) [Field F] {L : Type} [NontriviallyNormedField L] [Algebra F L]

theorem affine_dense_of_tuples
    (hd : ∀ {ι : Type} [Fintype ι] (x : ι → L) (R : Finset (MvPolynomial ι F)),
      (∀ r ∈ R, aeval x r = 0) →
      x ∈ closure (Set.range (fun y : {y : ι → F // ∀ r ∈ R, aeval y r = 0} =>
        fun i => algebraMap F L (y.val i))))
    (A : Type) [CommRing A] [Algebra F A] [Algebra.FiniteType F A] (x : A →ₐ[F] L) :
    (fun a => x a) ∈ closure (Set.range (fun e : A →ₐ[F] F => fun a => algebraMap F L (e a))) := by
  classical
  obtain ⟨n,g,R,_,gen,hr,lift⟩ := affine_generators F (∅ : Finset A)
  have surj : Function.Surjective (aeval (R := F) g) := by
    have le : Algebra.adjoin F (Set.range g) ≤ (aeval (R := F) g).range := by
      apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      exact ⟨X i,aeval_X g i⟩
    rw [gen] at le
    exact fun a => le (show a ∈ (⊤ : Subalgebra F A) from trivial)
  choose p hp using surj
  let f : (Fin n → L) → A → L := fun v a => aeval v (p a)
  have cf : Continuous f := continuous_pi fun a => continuous_aeval_family L (p a)
  have comp (e : A →ₐ[F] L) : aeval (fun i => e (g i)) = e.comp (aeval (R := F) g) := by
    ext i
    simp
  have apply_f (e : A →ₐ[F] L) : f (fun i => e (g i)) = fun a => e a := by
    funext a
    unfold f
    rw [comp,AlgHom.comp_apply,hp]
  have h := hd (fun i => x (g i)) R (by
    intro r h
    rw [comp,AlgHom.comp_apply,hr r h,map_zero])
  rw [← apply_f x]
  refine closure_mono ?_ (image_closure_subset_closure_image cf (Set.mem_image_of_mem f h))
  rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
  obtain ⟨e,he⟩ := lift y.val y.property
  refine ⟨e,?_⟩
  have eq : (fun i => algebraMap F L (y.val i)) =
      fun i => ((Algebra.ofId F L).comp e) (g i) := by
    funext i
    rw [← he]
    rfl
  exact ((congrArg f eq).trans (apply_f ((Algebra.ofId F L).comp e))).symm

end Q484.Curve


