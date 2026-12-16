import Q484.Crystal.TraceIdempotentGroup

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
namespace Q484.Crystal

universe u
variable {B R : Type u} [CommRing B] [CommRing R]

theorem trace_quotient_pushout (h : B →+* R) (I : Ideal B)
    (j : (B ⧸ I) →+* (R ⧸ I.map h))
    (hj : ∀ b, j (Ideal.Quotient.mk I b) = Ideal.Quotient.mk (I.map h) (h b)) :
    IsPushout (CommRingCat.ofHom h) (CommRingCat.ofHom (Ideal.Quotient.mk I))
      (CommRingCat.ofHom (Ideal.Quotient.mk (I.map h))) (CommRingCat.ofHom j) := by
  let f := CommRingCat.ofHom h
  let g := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let l := CommRingCat.ofHom (Ideal.Quotient.mk (I.map h))
  let r := CommRingCat.ofHom j
  have w : f ≫ l = g ≫ r := by
    ext b
    exact (hj b).symm
  have wc (s : PushoutCocone f g) (b : B) :
      s.inl.hom (h b) = s.inr.hom (Ideal.Quotient.mk I b) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) b
  have kill (s : PushoutCocone f g) : I.map h ≤ RingHom.ker s.inl.hom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    change s.inl.hom (h b) = 0
    rw [wc,Ideal.Quotient.eq_zero_iff_mem.mpr hb,map_zero]
  let d := fun s : PushoutCocone f g =>
    CommRingCat.ofHom (Ideal.Quotient.lift (I.map h) s.inl.hom (fun a ha => kill s ha))
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk w d (fun _ => rfl) ?_ ?_)
  · intro s
    ext b
    change (d s).hom (j (Ideal.Quotient.mk I b)) = s.inr.hom (Ideal.Quotient.mk I b)
    rw [hj]
    exact wc s b
  · intro s m hm _
    ext b
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hm) b

noncomputable def trace_branch_residue (B R : Type u) [CommRing B] [IsLocalRing B]
    [CommRing R] [Algebra B R] :
    ResidueField B →+* (R ⧸ (maximalIdeal B).map (algebraMap B R)) :=
  Ideal.Quotient.lift (maximalIdeal B) ((traceClosedMap B R).comp (algebraMap B R))
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))

theorem trace_branch_cartesian (B R : Type u) [CommRing B] [IsLocalRing B]
    [CommRing R] [Algebra B R] :
    IsPullback (Spec.map (CommRingCat.ofHom (traceClosedMap B R)))
      (Spec.map (CommRingCat.ofHom (trace_branch_residue B R)))
      (Spec.map (CommRingCat.ofHom (algebraMap B R)))
      (Spec.map (CommRingCat.ofHom (residue B))) := by
  apply isPullback_SpecMap_of_isPushout
  exact trace_quotient_pushout (algebraMap B R) (maximalIdeal B)
    (trace_branch_residue B R) (fun _ => rfl)

end Q484.Crystal
