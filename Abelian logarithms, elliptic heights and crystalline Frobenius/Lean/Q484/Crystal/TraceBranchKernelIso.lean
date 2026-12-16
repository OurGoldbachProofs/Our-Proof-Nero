import Q484.Crystal.TraceBranchSpec
import Q484.Crystal.TraceTorsionFactor

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
universe u
set_option maxHeartbeats 1800000

theorem trace_branch_kernel_iso {k H A : Type u} [Field k] [CommRing H] [CommRing A]
    [Algebra k H] [Algebra k A] {X : Scheme.{u}}
    (tors : Spec (.of H) ⟶ X) [Mono tors] (O : Spec (.of k) ⟶ X)
    (β δ n : X ⟶ X) (comp : β ≫ δ = n) (zero : O ≫ δ = O)
    (ker : IsPullback tors (Spec.map (CommRingCat.ofHom (algebraMap k H))) n O)
    (ι : Spec (.of A) ⟶ X) [Mono ι]
    (kerβ : IsPullback ι (Spec.map (CommRingCat.ofHom (algebraMap k A))) β O)
    (e : H)
    (cut : ∀ (T : Type u) [CommRing T] [Algebra k T] (v : H →ₐ[k] T),
      v e = 1 ↔ Spec.map (CommRingCat.ofHom v.toRingHom) ≫ tors ≫ β =
        Spec.map (CommRingCat.ofHom (algebraMap k T)) ≫ O) :
    ∃ g : Spec (.of (H ⧸ Ideal.span ({1-e} : Set H))) ≅ Spec (.of A),
      g.hom ≫ ι = traceBranchSpec e ≫ tors ∧
      g.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) =
        Spec.map (CommRingCat.ofHom (algebraMap k (H ⧸ Ideal.span ({1-e} : Set H)))) := by
  let Q := H ⧸ Ideal.span ({1-e} : Set H)
  let q : H →ₐ[k] Q := Ideal.Quotient.mkₐ k (Ideal.span ({1-e} : Set H))
  have hq : q e = 1 := by
    have h : q (1-e) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))
    rw [map_sub,map_one,sub_eq_zero] at h
    exact h.symm
  have kill : (traceBranchSpec e ≫ tors) ≫ β =
      Spec.map (CommRingCat.ofHom (algebraMap k Q)) ≫ O := by
    rw [Category.assoc]
    exact (cut Q q).mp hq
  let f := kerβ.lift (traceBranchSpec e ≫ tors) (Spec.map (CommRingCat.ofHom (algebraMap k Q))) kill
  have hf : f ≫ ι = traceBranchSpec e ≫ tors := by unfold f; simp
  obtain ⟨v,hv,_⟩ := trace_torsion_factor tors O β δ n comp zero ker ι kerβ.w
  have he : v e = 1 := by
    apply (cut A v).mpr
    rw [← Category.assoc,hv,kerβ.w]
  obtain ⟨g,hg,_⟩ := (trace_branch_spec_factor k e v).mp he
  have hg' : g ≫ traceBranchSpec e ≫ tors = ι := by rw [← Category.assoc,hg,hv]
  have id₁ : f ≫ g = 𝟙 _ := by
    apply (cancel_mono (traceBranchSpec e ≫ tors)).mp
    rw [Category.assoc,hg',hf,Category.id_comp]
  have id₂ : g ≫ f = 𝟙 _ := by
    apply (cancel_mono ι).mp
    rw [Category.assoc,hf,hg',Category.id_comp]
  refine ⟨⟨f,g,id₁,id₂⟩,hf,?_⟩
  change f ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = _
  unfold f
  simp

end Q484.Crystal
