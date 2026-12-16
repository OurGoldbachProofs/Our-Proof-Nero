import Q484.Readout.TranslatedChart
import Q484.Geometry.Adapted
import Q484.Geometry.SectionScalar

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Q484.FourierCut
open Q484.Geometry Q484.Readout Q484.Arch Q484.TangentBase

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {n d : ℕ}

set_option maxHeartbeats 3200000

noncomputable def affineExpEval (T : Over (Spec (.of K)))
    (p : (Fin d → ℂ) → (Over.mk (fieldSpecMap K ℂ) ⟶ T)) (y : Fin d → ℂ) :
    Γ(T.left, ⊤) →+* ℂ :=
  (Scheme.ΓSpecIso (.of ℂ)).hom.hom.comp (p y).left.appTop.hom

private theorem affineValue {T : Over (Spec (.of K))}
    (j : T ⟶ E.total) [IsOpenImmersion j.left]
    (s : Γ(T.left, ⊤)) (p : Over.mk (fieldSpecMap K ℂ) ⟶ T)
    (hp : (p.left ≫ j.left) (⊥ : PrimeSpectrum ℂ) ∈ j.left ''ᵁ ⊤) :
    sectionValue (j.left ''ᵁ ⊤) ((j.left.appIso ⊤).inv s) (p.left ≫ j.left) hp =
      sectionScalar T ℂ s p := by
  rw [← sectionValue_pullLE j.left (j.left ''ᵁ ⊤) ⊤ (j.left.preimage_image_eq ⊤).ge
    _ p.left (by trivial), ← j.left.appIso_hom' ⊤]
  have hi := ConcreteCategory.congr_hom (j.left.appIso ⊤).inv_hom_id s
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hi
  rw [hi]
  unfold sectionValue sectionScalar
  have happ : p.left.appLE ⊤ ⊤ (show ⊤ ≤ p.left ⁻¹ᵁ ⊤ from le_rfl) = p.left.appTop :=
    Scheme.Hom.appLE_eq_app p.left (U := ⊤)
  rw [happ]

private theorem affineTranslate (x y : fieldRows E.total ℂ) :
    ambientBasePoint y.toMul ≫ pointTranslation (ambientAddEquiv E.total ℂ x) =
      ambientBasePoint (x + y).toMul :=
  (pointTranslation_apply (ambientAddEquiv E.total ℂ x)
    (ambientAddEquiv E.total ℂ y)).trans
    (congrArg Additive.toMul (map_add (ambientAddEquiv E.total ℂ) x y).symm)

theorem affineExpEval_analytic
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (h : complexExponential E exp)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (b : fieldRows E.total ℂ) (M : (Fin d → ℂ) →L[ℂ] (Fin n → ℂ))
    {T : Over (Spec (.of K))} (j : T ⟶ E.total) [IsOpenImmersion j.left]
    (p : (Fin d → ℂ) → (Over.mk (fieldSpecMap K ℂ) ⟶ T))
    {S : Set (Fin d → ℂ)}
    (hmS : ∀ a ∈ S, (b + exp (t.symm (M a))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈
      j.left ''ᵁ ⊤)
    (hp : ∀ y, (b + exp (t.symm (M y))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈
      j.left ''ᵁ ⊤ → p y ≫ j = (b + exp (t.symm (M y))).toMul)
    (s : Γ(T.left, ⊤)) : AnalyticOnNhd ℂ (fun y => affineExpEval T p y s) S := by
  intro a ha
  let x := b + exp (t.symm (M a))
  let R := pointTranslation (ambientAddEquiv E.total ℂ x)
  let r := R.left ≫ baseProj E.total ℂ
  let U := j.left ''ᵁ ⊤
  have hr (y : fieldRows E.total ℂ) :
      (ambientBasePoint y.toMul).left ≫ r = (x + y).toMul.left := by
    change (ambientBasePoint y.toMul).left ≫ R.left ≫ baseProj E.total ℂ = _
    rw [← Category.assoc]
    change (ambientBasePoint y.toMul ≫ R).left ≫ baseProj E.total ℂ = _
    unfold R
    rw [affineTranslate (E := E)]
    exact ambientBasePoint_fst _
  have h0 : (baseOrigin ℂ E.origin).left ≫ r = (p a).left ≫ j.left := by
    have hz : baseOrigin ℂ E.origin = ambientBasePoint (0 : fieldRows E.total ℂ).toMul := by
      rw [Q484.Local.baseOrigin_one]
      exact (congrArg Additive.toMul (map_zero (ambientAddEquiv E.total ℂ))).symm
    rw [hz, hr, add_zero]
    exact congrArg (fun w : Over.mk (fieldSpecMap K ℂ) ⟶ E.total => w.left)
      (hp a (hmS a ha)).symm
  have hm : pointSupport _ (baseOrigin ℂ E.origin) ∈ r ⁻¹ᵁ U := by
    change ((baseOrigin ℂ E.origin).left ≫ r) (⊥ : PrimeSpectrum ℂ) ∈ U
    rw [h0]
    exact (j.left.preimage_image_eq ⊤).ge (show (p a).left (⊥ : PrimeSpectrum ℂ) ∈
      (⊤ : T.left.Opens) from trivial)
  obtain ⟨f, hf, he, _⟩ := h t _ hm (r.app U ((j.left.appIso ⊤).inv s))
  let u := fun y => M y - M a
  have hu : AnalyticAt ℂ u a := (M.analyticAt a).sub analyticAt_const
  have hu0 : u a = 0 := sub_self _
  rw [← hu0] at hf he
  apply (hf.comp hu).congr
  filter_upwards [hu.continuousAt.eventually he] with y hy
  have hx : x + exp (t.symm (u y)) = b + exp (t.symm (M y)) := by
    unfold x
    rw [add_assoc, ← map_add, ← map_add]
    simp [u]
  have hh : ∃ hy' : ((ambientBasePoint (exp (t.symm (u y))).toMul).left ≫ r)
      (⊥ : PrimeSpectrum ℂ) ∈ U, f (u y) = sectionValue U ((j.left.appIso ⊤).inv s)
        ((ambientBasePoint (exp (t.symm (u y))).toMul).left ≫ r) hy' := hy
  rw [hr, hx] at hh
  have hpy := hp y hh.choose
  rw [← hpy] at hh
  obtain ⟨hm', he'⟩ := hh
  exact he'.trans (affineValue (E := E) j s (p y) hm')

theorem exists_affineExpEval
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (h : complexExponential E exp)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (b : fieldRows E.total ℂ) (M : (Fin d → ℂ) →L[ℂ] (Fin n → ℂ))
    {T : Over (Spec (.of K))} (j : T ⟶ E.total) [IsOpenImmersion j.left]
    {S : Set (Fin d → ℂ)} (hs : S.Nonempty)
    (hmS : ∀ a ∈ S, (b + exp (t.symm (M a))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈
      j.left ''ᵁ ⊤) :
    ∃ p : (Fin d → ℂ) → (Over.mk (fieldSpecMap K ℂ) ⟶ T),
      (∀ y, (b + exp (t.symm (M y))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈
        j.left ''ᵁ ⊤ → p y ≫ j = (b + exp (t.symm (M y))).toMul) ∧
      ∀ s : Γ(T.left, ⊤), AnalyticOnNhd ℂ (fun y => affineExpEval T p y s) S := by
  classical
  let x := fun y => (b + exp (t.symm (M y))).toMul
  have hl (y) (hy : (x y).left (⊥ : PrimeSpectrum ℂ) ∈ j.left ''ᵁ ⊤) :
      ∃ w : Over.mk (fieldSpecMap K ℂ) ⟶ T, w ≫ j = x y := by
    have hr : Set.range (x y).left ⊆ Set.range j.left := by
      rintro _ ⟨z, rfl⟩
      rw [show z = (⊥ : PrimeSpectrum ℂ) from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]
      obtain ⟨u, _, hu⟩ := hy
      exact ⟨u, hu⟩
    let w := IsOpenImmersion.lift j.left (x y).left hr
    have hf : w ≫ j.left = (x y).left := IsOpenImmersion.lift_fac _ _ _
    have hw : w ≫ T.hom = fieldSpecMap K ℂ := by
      rw [← Over.w j, ← Category.assoc, hf]
      exact Over.w _
    exact ⟨Over.homMk w hw, Over.OverMorphism.ext hf⟩
  obtain ⟨a, ha⟩ := hs
  let p := fun y => if hy : (x y).left (⊥ : PrimeSpectrum ℂ) ∈ j.left ''ᵁ ⊤ then
    (hl y hy).choose else (hl a (hmS a ha)).choose
  have hp (y) (hy : (x y).left (⊥ : PrimeSpectrum ℂ) ∈ j.left ''ᵁ ⊤) :
      p y ≫ j = x y := by
    simp only [p, dite_eq_left hy]
    exact (hl y hy).choose_spec
  exact ⟨p, hp, affineExpEval_analytic h t b M j p hmS hp⟩

end Q484.FourierCut
