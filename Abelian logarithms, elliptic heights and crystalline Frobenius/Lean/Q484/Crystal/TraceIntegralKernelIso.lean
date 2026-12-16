import Q484.Crystal.TraceBranchFiber

open CategoryTheory AlgebraicGeometry IsLocalRing
namespace Q484.Crystal
universe u
set_option maxHeartbeats 2600000

theorem trace_integral_kernel_iso {B R : Type u} [CommRing B] [IsLocalRing B]
    [CommRing R] [Algebra B R] {k H A : Type u} [Field k] [CommRing H] [CommRing A]
    [Algebra k H] [Algebra k A] {X : Scheme.{u}}
    (tors : Spec (.of H) ⟶ X) [Mono tors] (O : Spec (.of k) ⟶ X)
    (β δ n : X ⟶ X) (comp : β ≫ δ = n) (zero : O ≫ δ = O)
    (ker : IsPullback tors (Spec.map (CommRingCat.ofHom (algebraMap k H))) n O)
    (ι : Spec (.of A) ⟶ X) [Mono ι]
    (kerβ : IsPullback ι (Spec.map (CommRingCat.ofHom (algebraMap k A))) β O)
    (q : H ≃+* R ⧸ (maximalIdeal B).map (algebraMap B R)) (a : R)
    (cut : ∀ (T : Type u) [CommRing T] [Algebra k T] (v : H →ₐ[k] T),
      v (q.symm (traceClosedMap B R a)) = 1 ↔
        Spec.map (CommRingCat.ofHom v.toRingHom) ≫ tors ≫ β =
        Spec.map (CommRingCat.ofHom (algebraMap k T)) ≫ O)
    {Y : Scheme.{u}} (π : X ⟶ Y) (t : Spec (.of R) ⟶ Y)
    (ht : tors ≫ π = Spec.map (CommRingCat.ofHom
      (q.symm.toRingHom.comp (traceClosedMap B R))) ≫ t) :
    ∃ g : Spec (.of ((R ⧸ Ideal.span ({1-a} : Set R)) ⧸ (maximalIdeal B).map
        (algebraMap B (R ⧸ Ideal.span ({1-a} : Set R))))) ≅ Spec (.of A),
      g.hom ≫ ι ≫ π =
        Spec.map (CommRingCat.ofHom (traceClosedMap B (R ⧸ Ideal.span ({1-a} : Set R)))) ≫
          traceBranchSpec a ≫ t := by
  obtain ⟨g,hg,_⟩ := trace_branch_kernel_iso tors O β δ n comp zero ker ι kerβ
    (q.symm (traceClosedMap B R a)) cut
  refine ⟨traceSpecEquiv (traceBranchFiber q a) ≪≫ g,?_⟩
  rw [Iso.trans_hom,Category.assoc,← Category.assoc g.hom,hg,Category.assoc,ht]
  simpa only [Category.assoc] using
    congrArg (fun f => f ≫ t) (trace_branch_fiber_spec q a)

end Q484.Crystal
