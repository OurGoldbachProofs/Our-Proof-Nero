import Q484.JointCrystal.CurveLocalEpi
import Q484.JointCrystal.CurveLocalSectionPull
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] {X Y A G T : Over (Spec (.of K))}
theorem curveDescendExtension (p : X ⟶ A) [EffectiveEpi p.left] (f : X ⟶ Y)
    (hc : ∀ (U : Over (Spec (.of K))) (a b : U ⟶ X),
      a ≫ p = b ≫ p → a ≫ f = b ≫ f) :
    ∃ g : A ⟶ Y, p ≫ g = f := by
  have h : ∀ {W : Scheme.{0}} (a b : W ⟶ X.left),
      a ≫ p.left = b ≫ p.left → a ≫ f.left = b ≫ f.left := by
    intro W a b hab
    have hw : b ≫ X.hom = a ≫ X.hom := by
      rw [← Over.w p, ← Category.assoc, ← Category.assoc, hab]
    let T := Over.mk (a ≫ X.hom)
    let u : T ⟶ X := Over.homMk a rfl
    let v : T ⟶ X := Over.homMk b hw
    exact congrArg (fun t : T ⟶ Y => t.left) (hc T u v (Over.OverMorphism.ext hab))
  let g := EffectiveEpi.desc p.left f.left h
  have hg : p.left ≫ g = f.left := EffectiveEpi.fac _ _ h
  have hw : g ≫ Y.hom = A.hom := by
    apply (cancel_epi p.left).mp
    rw [← Category.assoc, hg, Over.w f, Over.w p]
  exact ⟨Over.homMk g hw, Over.OverMorphism.ext hg⟩


private theorem curveOpenRestrict {U V : X.left.Opens} (h : U ≤ V) :
    ∃ j : openSource X U ⟶ openSource X V, j ≫ openArrow X V = openArrow X U := by
  have hr : Set.range U.ι ⊆ Set.range V.ι := by
    rw [U.range_ι,V.range_ι]
    exact h
  let z := IsOpenImmersion.lift V.ι U.ι hr
  have hz : z ≫ V.ι = U.ι := IsOpenImmersion.lift_fac _ _ _
  have hw : z ≫ (openSource X V).hom = (openSource X U).hom := by
    change z ≫ V.ι ≫ X.hom = U.ι ≫ X.hom
    rw [← Category.assoc,hz]
  exact ⟨Over.homMk z hw,Over.OverMorphism.ext hz⟩

variable (p : G ⟶ A)
    (sections : ∀ a : A.left, ∃ V : A.left.Opens, a ∈ V ∧
      ∃ s : openSource A V ⟶ G, s ≫ p = openArrow A V)

include sections in
theorem curveProductEpi : EffectiveEpi (prod.map p p).left := by
  apply curveLocalSectionEpi
  intro x
  obtain ⟨U,hu,s,hs⟩ := curve_local_section_pullback p sections (prod.fst : A ⨯ A ⟶ A) x
  obtain ⟨V,hv,t,ht⟩ := curve_local_section_pullback p sections (prod.snd : A ⨯ A ⟶ A) x
  obtain ⟨i,hi⟩ := curveOpenRestrict (X := A ⨯ A) (show U ⊓ V ≤ U from inf_le_left)
  obtain ⟨j,hj⟩ := curveOpenRestrict (X := A ⨯ A) (show U ⊓ V ≤ V from inf_le_right)
  refine ⟨U ⊓ V,⟨hu,hv⟩,prod.lift (i ≫ s) (j ≫ t),?_⟩
  apply prod.hom_ext
  · rw [Category.assoc,prod.map_fst,prod.lift_fst_assoc,Category.assoc,hs,← Category.assoc,hi]
  · rw [Category.assoc,prod.map_snd,prod.lift_snd_assoc,Category.assoc,ht,← Category.assoc,hj]

include sections in
theorem curveFibreDescent (d : G ⨯ G ⟶ T)
    (h : ∀ (U : Over (Spec (.of K))) (a b c e : U ⟶ G),
      a ≫ p = c ≫ p → b ≫ p = e ≫ p →
      prod.lift a b ≫ d = prod.lift c e ≫ d) :
    ∃ δ : A ⨯ A ⟶ T, prod.map p p ≫ δ = d := by
  letI := curveProductEpi p sections
  apply curveDescendExtension
  intro U a b hab
  have h₁ := congrArg (fun z : U ⟶ A ⨯ A => z ≫ prod.fst) hab
  have h₂ := congrArg (fun z : U ⟶ A ⨯ A => z ≫ prod.snd) hab
  simp only [Category.assoc,prod.map_fst,prod.map_snd] at h₁ h₂
  have he := h U (a ≫ prod.fst) (a ≫ prod.snd) (b ≫ prod.fst) (b ≫ prod.snd)
    (by rw [Category.assoc,Category.assoc]; exact h₁)
    (by rw [Category.assoc,Category.assoc]; exact h₂)
  have eta (z : U ⟶ G ⨯ G) : prod.lift (z ≫ prod.fst) (z ≫ prod.snd) = z := by
    apply prod.hom_ext
    · exact prod.lift_fst _ _
    · exact prod.lift_snd _ _
  rw [eta,eta] at he
  exact he

variable {S : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
  [GrpObj A] [IsMonHom p] [GrpObj Y] [IsCommMonObj Y]

include sections in
theorem curveDefectDescent (i : S ⟶ G) (j : T ⟶ Y) [Mono j]
    (ker : ∀ U (x : U ⟶ G), x ≫ p = 1 → ∃ z, z ≫ i = x)
    (f : G ⟶ Y) (action : S ⟶ Y)
    (equiv : ∀ U (x : U ⟶ G) (z : U ⟶ S),
      (x * (z ≫ i)) ≫ f = (x ≫ f) * (z ≫ action))
    (d : G ⨯ G ⟶ T)
    (defect : ∀ U (x y : U ⟶ G), (prod.lift x y ≫ d) ≫ j =
      ((x * y) ≫ f) / ((x ≫ f) * (y ≫ f))) :
    ∃ δ : A ⨯ A ⟶ T, prod.map p p ≫ δ = d := by
  apply curveFibreDescent p sections
  intro U a b c e ha hb
  have factor (x y : U ⟶ G) (h : x ≫ p = y ≫ p) : ∃ z : U ⟶ S, x = y * (z ≫ i) := by
    obtain ⟨z,hz⟩ := ker U (x/y) (by rw [GrpObj.div_comp,h,div_eq_mul_inv,mul_inv_cancel])
    exact ⟨z,by rw [hz,mul_comm,div_mul_cancel]⟩
  obtain ⟨z,rfl⟩ := factor a c ha
  obtain ⟨w,rfl⟩ := factor b e hb
  apply (cancel_mono j).mp
  rw [defect,defect,show c * (z ≫ i) * (e * (w ≫ i)) =
      c * e * (z ≫ i) * (w ≫ i) by ac_rfl]
  rw [equiv,equiv,equiv,equiv]
  rw [show (c ≫ f) * (z ≫ action) * ((e ≫ f) * (w ≫ action)) =
      (c ≫ f) * (e ≫ f) * (z ≫ action) * (w ≫ action) by ac_rfl,
      mul_div_mul_right_eq_div,mul_div_mul_right_eq_div]

end Q484.JointCrystal
