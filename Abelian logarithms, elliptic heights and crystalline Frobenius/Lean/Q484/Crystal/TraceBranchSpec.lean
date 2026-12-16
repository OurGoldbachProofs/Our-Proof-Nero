import Q484.Crystal.TraceIdempotentSubgroup

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
universe u
variable {R T : Type u} [CommRing R] [CommRing T]

noncomputable def traceBranchSpec (e : R) :
    Spec (.of (R ⧸ Ideal.span ({1-e} : Set R))) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({1-e} : Set R))))

instance trace_branch_spec_closed (e : R) : IsClosedImmersion (traceBranchSpec e) :=
  IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({1-e} : Set R))))
    (fun a => Ideal.Quotient.mk_surjective a)

set_option backward.isDefEq.respectTransparency false in
theorem trace_branch_spec_factor (B : Type*) [CommRing B] [Algebra B R] [Algebra B T]
    (e : R) (x : R →ₐ[B] T) :
    x e = 1 ↔ ∃! y : Spec (.of T) ⟶ Spec (.of (R ⧸ Ideal.span ({1-e} : Set R))),
      y ≫ traceBranchSpec e = Spec.map (CommRingCat.ofHom x.toRingHom) := by
  let I := Ideal.span ({1-e} : Set R)
  let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
  constructor
  · intro h
    obtain ⟨z,hz,_⟩ := (trace_branch_factor B e x).mp h
    have eq : Spec.map (CommRingCat.ofHom z.toRingHom) ≫ traceBranchSpec e =
        Spec.map (CommRingCat.ofHom x.toRingHom) := by
      change Spec.map (CommRingCat.ofHom z.toRingHom) ≫ Spec.map q = _
      rw [← Spec.map_comp]
      exact congrArg (fun g : R →ₐ[B] T => Spec.map (CommRingCat.ofHom g.toRingHom)) hz
    refine ⟨_,eq,?_⟩
    intro y hy
    exact (cancel_mono (traceBranchSpec e)).mp (hy.trans eq.symm)
  · rintro ⟨y,hy,_⟩
    have eq : q ≫ Spec.preimage y = CommRingCat.ofHom x.toRingHom := by
      apply Spec.map_injective
      rw [Spec.map_comp,Spec.map_preimage]
      exact hy
    have h := ConcreteCategory.congr_hom eq (1-e)
    change (Spec.preimage y).hom (Ideal.Quotient.mk I (1-e)) = x (1-e) at h
    have hz : Ideal.Quotient.mk I (1-e) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [hz,map_zero,map_sub,map_one] at h
    exact (sub_eq_zero.mp h.symm).symm

theorem trace_branch_spec_over (B : Type u) [CommRing B] [Algebra B R] (e : R) :
    traceBranchSpec e ≫ Spec.map (CommRingCat.ofHom (algebraMap B R)) =
      Spec.map (CommRingCat.ofHom
        (algebraMap B (R ⧸ Ideal.span ({1-e} : Set R)))) := by
  unfold traceBranchSpec
  rw [← Spec.map_comp]
  rfl

theorem trace_branch_spec_factor_over (B : Type u) [CommRing B]
    [Algebra B R] [Algebra B T] (e : R) (x : R →ₐ[B] T) :
    x e = 1 ↔ ∃! y : Spec (.of T) ⟶ Spec (.of (R ⧸ Ideal.span ({1-e} : Set R))),
      y ≫ traceBranchSpec e = Spec.map (CommRingCat.ofHom x.toRingHom) ∧
      y ≫ Spec.map (CommRingCat.ofHom (algebraMap B (R ⧸ Ideal.span ({1-e} : Set R)))) =
        Spec.map (CommRingCat.ofHom (algebraMap B T)) := by
  rw [trace_branch_spec_factor B e x]
  have base : Spec.map (CommRingCat.ofHom x.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap B R)) =
      Spec.map (CommRingCat.ofHom (algebraMap B T)) := by
    rw [← Spec.map_comp]
    congr 1
    ext b
    exact x.commutes b
  constructor
  · rintro ⟨y,hy,uniq⟩
    refine ⟨y,⟨hy,?_⟩,fun z hz => uniq z hz.1⟩
    rw [← trace_branch_spec_over B e,← Category.assoc,hy,base]
  · rintro ⟨y,hy,_⟩
    exact ⟨y,hy.1,fun z hz => (cancel_mono (traceBranchSpec e)).mp (hz.trans hy.1.symm)⟩

end Q484.Crystal
