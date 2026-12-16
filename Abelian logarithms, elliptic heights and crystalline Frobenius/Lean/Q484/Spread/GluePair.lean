import Q484.Spread.AffineOverlap

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Spread.CoverModel
noncomputable section
variable {K E : Type} [Field K] [Field E] [Algebra E K]
  {X : Scheme.{0}} {f : X ⟶ Spec (.of K)} {U : X.OpenCover} (C : CoverModel f U E)

abbrev patch (i : U.I₀) := (C.obj (.inl i)).left
abbrev overlap (i j : U.I₀) := (C.obj (.inr (i,j))).left
abbrev first (i j : U.I₀) : C.overlap i j ⟶ C.patch i := (C.arrow (i,j,false)).left
abbrev second (i j : U.I₀) : C.overlap i j ⟶ C.patch j := (C.arrow (i,j,true)).left
abbrev proj (i : U.I₀) : U.X i ⟶ C.patch i := (C.model (.inl i)).proj
abbrev proj₂ (i j : U.I₀) : pullback (U.f i) (U.f j) ⟶ C.overlap i j :=
  (C.model (.inr (i,j))).proj

instance first_open (i j : U.I₀) : IsOpenImmersion (C.first i j) := C.arrow_open (i,j,false)
instance second_open (i j : U.I₀) : IsOpenImmersion (C.second i j) := C.arrow_open (i,j,true)

@[reassoc] theorem proj_first (i j : U.I₀) :
    C.proj₂ i j ≫ C.first i j = pullback.fst _ _ ≫ C.proj i :=
  (C.compatibility (i,j,false)).symm

@[reassoc] theorem proj_second (i j : U.I₀) :
    C.proj₂ i j ≫ C.second i j = pullback.snd _ _ ≫ C.proj j :=
  (C.compatibility (i,j,true)).symm

theorem first_square (i j : U.I₀) :
    IsPullback (pullback.fst (U.f i) (U.f j)) (C.proj₂ i j) (C.proj i) (C.first i j) :=
  C.arrow_cartesian (i,j,false)

instance proj₂_flat (i j : U.I₀) : Flat (C.proj₂ i j) :=
  (C.model (.inr (i,j))).proj_fpqc.1.2
instance proj₂_surj (i j : U.I₀) : Surjective (C.proj₂ i j) :=
  (C.model (.inr (i,j))).proj_fpqc.1.1
instance proj_flat (i : U.I₀) : Flat (C.proj i) := (C.model (.inl i)).proj_fpqc.1.2
instance proj_surj (i : U.I₀) : Surjective (C.proj i) := (C.model (.inl i)).proj_fpqc.1.1

theorem lift_pair {i j : U.I₀} {T W : Scheme.{0}} (a : T ⟶ C.patch i)
    (b : T ⟶ C.patch j) (q : W ⟶ T) [Flat q] [Surjective q]
    (x : W ⟶ U.X i) (y : W ⟶ U.X j)
    (hx : x ≫ C.proj i = q ≫ a) (hy : y ≫ C.proj j = q ≫ b)
    (h : x ≫ U.f i = y ≫ U.f j) :
    ∃ z : T ⟶ C.overlap i j, z ≫ C.first i j = a ∧ z ≫ C.second i j = b := by
  let w := pullback.lift x y h ≫ C.proj₂ i j
  have hw : w ≫ C.first i j = q ≫ a := by
    unfold w
    rw [Category.assoc, C.proj_first, pullback.lift_fst_assoc, hx]
  have hr : Set.range a ⊆ Set.range (C.first i j) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, rfl⟩ := q.surjective t
    exact ⟨w u, by rw [← Scheme.Hom.comp_apply, hw, Scheme.Hom.comp_apply]⟩
  let z := IsOpenImmersion.lift (C.first i j) a hr
  have hz : z ≫ C.first i j = a := IsOpenImmersion.lift_fac _ _ _
  refine ⟨z, hz, ?_⟩
  have he : q ≫ z = w := by rw [← cancel_mono (C.first i j), Category.assoc, hz, hw]
  have : Epi q := Flat.epi_of_flat_of_surjective q
  rw [← cancel_epi q, ← Category.assoc, he]
  unfold w
  rw [Category.assoc, C.proj_second, pullback.lift_snd_assoc, hy]

theorem transition_exists (i j : U.I₀) :
    ∃ z : C.overlap i j ⟶ C.overlap j i,
      z ≫ C.first j i = C.second i j ∧ z ≫ C.second j i = C.first i j :=
  C.lift_pair _ _ (C.proj₂ i j) (pullback.snd _ _) (pullback.fst _ _)
    (C.proj_second i j).symm (C.proj_first i j).symm pullback.condition.symm

def transition (i j : U.I₀) := (C.transition_exists i j).choose

@[reassoc] theorem transition_first (i j : U.I₀) :
    C.transition i j ≫ C.first j i = C.second i j := (C.transition_exists i j).choose_spec.1

@[reassoc] theorem transition_second (i j : U.I₀) :
    C.transition i j ≫ C.second j i = C.first i j := (C.transition_exists i j).choose_spec.2

theorem transition_id (i : U.I₀) : C.transition i i = 𝟙 _ := by
  have : Epi (C.proj₂ i i) := Flat.epi_of_flat_of_surjective _
  rw [← cancel_mono (C.first i i), C.transition_first, Category.id_comp,
    ← cancel_epi (C.proj₂ i i), C.proj_first, C.proj_second,
    show pullback.snd (U.f i) (U.f i) = pullback.fst _ _ from
      (cancel_mono (U.f i)).mp pullback.condition.symm]

instance first_diag (i : U.I₀) : IsIso (C.first i i) := by
  obtain ⟨z,hz,_⟩ := C.lift_pair (𝟙 (C.patch i)) (𝟙 (C.patch i)) (C.proj i)
    (𝟙 _) (𝟙 _) (by simp) (by simp) rfl
  exact ⟨z, by rw [← cancel_mono (C.first i i), Category.assoc, hz, Category.comp_id,
    Category.id_comp], hz⟩

end
end Q484.Spread.CoverModel

