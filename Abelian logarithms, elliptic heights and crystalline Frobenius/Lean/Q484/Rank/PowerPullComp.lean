import Q484.Rank.PowerGerm
import Q484.Geometry.CompleteParameters

namespace Q484.Rank
open Q484.Geometry Q484.Spread AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj
noncomputable section

variable (A P : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
    (B : AbelianVariety K) {I : Type}
    (π : I → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))
    (e : B.variety.left ≅ pullback P.variety.hom (fieldSpecMap ℚ K))
    (he : e.hom ≫ pullback.snd _ _ = B.variety.hom)
    (ha : ∀ x y : B.points, powerBaseEquiv P K B e he (x+y) =
      powerBaseEquiv P K B e he x + powerBaseEquiv P K B e he y)

include ha in
theorem powerBaseMap_origin :
    B.origin.left ≫ (e.hom ≫ pullback.fst _ _) = fieldSpecMap ℚ K ≫ P.origin.left := by
  let u : B.points ≃+ P.pointsOver K :=
    { toEquiv := powerBaseEquiv P K B e he, map_add' := ha }
  rw [← Category.assoc]
  exact congrArg (fun z : P.pointsOver K => z.toMul.left)
    ((map_zero u).trans (map_zero (P.extend K)).symm)

theorem powerProjection_origin (i : I) :
    P.origin.left ≫ (π i).left = fieldSpecMap ℚ ℚ ≫ A.origin.left := by
  have hid : fieldSpecMap ℚ ℚ = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ)) = _
    rw [show algebraMap ℚ ℚ = RingHom.id ℚ from Subsingleton.elim _ _]
    change Spec.map (𝟙 (CommRingCat.of ℚ)) = _
    simp
  rw [hid, Category.id_comp]
  exact congrArg (fun z : fieldSource ℚ ⟶ A.variety => z.left)
    (MonObj.one_comp (X := fieldSource ℚ) (π i))

theorem localPull_power_comp
    (f : B.variety.left ⟶ P.variety.left) (g : P.variety.left ⟶ A.variety.left)
    (fg : B.variety.left ⟶ A.variety.left) (eq : fg = f ≫ g)
    (hf : B.origin.left ≫ f = fieldSpecMap ℚ K ≫ P.origin.left)
    (hg : P.origin.left ≫ g = fieldSpecMap ℚ ℚ ≫ A.origin.left)
    (hfg : B.origin.left ≫ fg = fieldSpecMap ℚ K ≫ A.origin.left)
    (a : Lie.localRing A.variety A.origin) :
    localPull (X := A.variety) (Y := B.variety) (e := A.origin) (d := B.origin) fg hfg a =
    localPull (X := P.variety) (Y := B.variety) (e := P.origin) (d := B.origin) f hf
      (localPull (X := A.variety) (Y := P.variety) (e := A.origin) (d := P.origin) g hg a) := by
  subst fg
  obtain ⟨C, hC⟩ := chart_of_germs A.variety A.origin (fun _ : Unit => a)
  have ha' : C.germ () = a := hC ()
  rw [← ha', localPull_germ C (f ≫ g) hfg, localPull_germ C g hg,
    localPull_germ (pullChart C g hg) f hf]
  rfl

include h ha in
theorem powerCoordinateMap_localPull (i : I) (a : Lie.localRing A.variety A.origin) :
    localPull (X := A.variety) (Y := B.variety) (e := A.origin) (d := B.origin)
      (powerCoordinateMap A P K B π e i) (powerCoordinateMap_zero A P K B π h e he ha i) a =
    localPull (X := P.variety) (Y := B.variety) (e := P.origin) (d := B.origin)
      (e.hom ≫ pullback.fst _ _) (powerBaseMap_origin P K B e he ha)
      (localPull (X := A.variety) (Y := P.variety) (e := A.origin) (d := P.origin)
        (π i).left (powerProjection_origin A P π i) a) :=
  localPull_power_comp A P K B _ _ _ (Category.assoc _ _ _).symm _ _ _ a

end
end Q484.Rank
