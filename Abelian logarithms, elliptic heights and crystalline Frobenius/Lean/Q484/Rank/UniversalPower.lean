import Q484.Rank.ExtensionMultiple

namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section

variable {K : Type} [Field K] {I : Type} [Fintype I]
    {X Y Z : Over (Spec (.of K))}

private def powerPost [GrpObj Y] [GrpObj Z] (f : Y ⟶ Z) [IsMonHom f] (T : Over (Spec (.of K))) :
    schemePoints Y T →+ schemePoints Z T where
  toFun x := Additive.ofMul (x.toMul ≫ f)
  map_zero' := congrArg Additive.ofMul (MonObj.one_comp (X := T) f)
  map_add' x y := congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul f)

private def powerSum [GrpObj Y] [IsCommMonObj Y] (v : I → (X ⟶ Y)) : X ⟶ Y :=
  (∑ i, Additive.ofMul (v i)).toMul

private theorem powerSum_comp [GrpObj Y] [IsCommMonObj Y] [GrpObj Z] [IsCommMonObj Z]
    (v : I → (X ⟶ Y)) (f : Y ⟶ Z) [IsMonHom f] :
    powerSum v ≫ f = powerSum (fun i => v i ≫ f) :=
  congrArg Additive.toMul (map_sum (powerPost f X) (fun i => Additive.ofMul (v i)) Finset.univ)

private theorem comp_powerSum [GrpObj Z] [IsCommMonObj Z] (f : X ⟶ Y) (v : I → (Y ⟶ Z)) :
    f ≫ powerSum v = powerSum (fun i => f ≫ v i) :=
  congrArg Additive.toMul (map_sum (restrictPoints Z f) (fun i => Additive.ofMul (v i)) Finset.univ)

private theorem powerSum_monoid [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]
    (v : I → (X ⟶ Y)) [∀ i, IsMonHom (v i)] : IsMonHom (powerSum v) := by
  apply isMonHom_of_additive
  intro T x y
  rw [comp_powerSum, comp_powerSum, comp_powerSum]
  have he : (∑ i, powerPost (v i) T (x+y)) =
      (∑ i, powerPost (v i) T x) + ∑ i, powerPost (v i) T y := by
    simp only [map_add, Finset.sum_add_distrib]
  exact congrArg Additive.toMul he

private theorem powerSum_diag [GrpObj Y] [IsCommMonObj Y]
    (v : I → (X ⟶ Y)) (j : I) (h : ∀ i, i ≠ j → v i = 1) :
    powerSum v = v j := by
  have he : ∑ i, Additive.ofMul (v i) = Additive.ofMul (v j) := by
    apply Fintype.sum_eq_single j
    intro i hi
    rw [h i hi]
    rfl
  exact congrArg Additive.toMul he

private theorem powerFan [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]
    (q : I → (X ⟶ Y)) [∀ i, IsMonHom (q i)] (r : I → (Y ⟶ X))
    (hd : ∀ i, r i ≫ q i = 𝟙 Y) (ho : ∀ i j, i ≠ j → r i ≫ q j = 1)
    (hs : powerSum (fun i => q i ≫ r i) = 𝟙 X) :
    Nonempty (IsLimit (Fan.mk (f := fun _ : I => Y) X q)) := by
  refine ⟨Fan.IsLimit.mk _ (fun s => powerSum (Y := X) (fun i => s.proj i ≫ r i)) ?_ ?_⟩
  · intro s j
    change powerSum (fun i => s.proj i ≫ r i) ≫ q j = s.proj j
    rw [powerSum_comp, powerSum_diag _ j]
    · rw [Category.assoc, hd, Category.comp_id]
    · intro i hi
      rw [Category.assoc, ho i j hi, MonObj.comp_one]
  · intro s m hm
    change s.pt ⟶ X at m
    change ∀ i, m ≫ q i = s.proj i at hm
    calc
      m = m ≫ powerSum (fun i => q i ≫ r i) := by rw [hs, Category.comp_id]
      _ = _ := by rw [comp_powerSum]; simp only [← Category.assoc, hm]

variable {A P : AbelianVariety K}

theorem universalPower (E : VectorExtension A) (F : VectorExtension P)
    (π : I → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))
    (hE : E.universal) (hF : F.universal) :
    ∃ q : I → (F.total ⟶ E.total), (∀ i, IsMonHom (q i)) ∧
      (∀ i, q i ≫ E.projection = F.projection ≫ π i) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : I => E.total) F.total q)) := by
  classical
  let a (i : I) : A.variety ⟶ P.variety :=
    Fan.IsLimit.lift h (fun j => if i = j then 𝟙 A.variety else 1)
  have ha (i j) : a i ≫ π j = if i = j then 𝟙 A.variety else 1 :=
    Fan.IsLimit.fac h (fun k => if i = k then 𝟙 A.variety else 1) j
  have ha' (i : I) : IsMonHom (a i) := by
    apply isMonHom_of_additive
    intro T x y
    apply Fan.IsLimit.hom_ext h
    intro j
    change ((x.toMul * y.toMul) ≫ a i) ≫ π j = ((x.toMul ≫ a i) * (y.toMul ≫ a i)) ≫ π j
    rw [MonObj.mul_comp _ _ (π j), Category.assoc, Category.assoc, Category.assoc, ha]
    split
    · simp
    · simp [MonObj.comp_one]
  choose q hq hqπ using fun i => extensionLift F E (π i) hF
  choose r hr hra using fun i => extensionLift E F (a i) hE
  refine ⟨q, hq, hqπ, powerFan q r ?_ ?_ ?_⟩
  · intro i
    apply extensionLift_unique E E (𝟙 A.variety) hE
    · rw [Category.assoc, hqπ, ← Category.assoc, hra, Category.assoc, ha, ite_eq_left rfl]
    · simp
  · intro i j hij
    have hone : IsMonHom (1 : A.variety ⟶ A.variety) := by
      rw [CategoryTheory.Hom.one_def]
      infer_instance
    have hone' : IsMonHom (1 : E.total ⟶ E.total) := by
      rw [CategoryTheory.Hom.one_def]
      infer_instance
    have hep : IsMonHom E.projection := isMonHom_of_additive _ E.additive
    apply extensionLift_unique E E 1 hE
    · rw [Category.assoc, hqπ, ← Category.assoc, hra, Category.assoc, ha, ite_eq_right hij]
    · rw [MonObj.one_comp, MonObj.comp_one]
  · have hfp : IsMonHom F.projection := isMonHom_of_additive _ F.additive
    have hsum : IsMonHom (powerSum (fun i => q i ≫ r i)) := powerSum_monoid _
    apply extensionLift_unique F F (𝟙 P.variety) hF
    · apply Fan.IsLimit.hom_ext h
      intro j
      change (powerSum (fun i => q i ≫ r i) ≫ F.projection) ≫ π j =
        (F.projection ≫ 𝟙 P.variety) ≫ π j
      rw [powerSum_comp, powerSum_comp, powerSum_diag _ j]
      · rw [Category.assoc (q j) (r j) F.projection, hra, Category.assoc, Category.assoc, ha, ite_eq_left rfl,
          Category.comp_id, hqπ, Category.comp_id]
      · intro i hi
        rw [Category.assoc (q i) (r i) F.projection, hra, Category.assoc, Category.assoc, ha, ite_eq_right hi,
          MonObj.comp_one, MonObj.comp_one]
    · simp

end
end Q484.Rank
