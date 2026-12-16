import Q484.FourierCut.AffinePole
import Q484.FourierCut.AffineAnalytic
import Q484.FourierCut.CoordinateBall
import Q484.Geometry.PolePoint

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.FourierCut
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout

variable {F : Type} [Field F] [Algebra F ℂ] {A : AbelianVariety F}
    {E : VectorExtension A} {n d : ℕ} {σ : Type} [Fintype σ]
    {T : Over (Spec (.of F))}

set_option maxHeartbeats 3200000

omit [Algebra F ℂ] in
private theorem basicChart_le {base : fieldSource F ⟶ E.total} (C : RegularChart E.total base σ)
    (j : T ⟶ E.total) (h : Γ(T.left, ⊤)) (hU : T.left.basicOpen h ≤ j.left ⁻¹ᵁ C.U) :
    ⊤ ≤ ((T.left.basicOpen h).ι ≫ j.left) ⁻¹ᵁ C.U := by
  intro x _
  have hx : (T.left.basicOpen h).ι x ∈ T.left.basicOpen h := x.property
  exact hU hx

noncomputable def basicChartSections {base : fieldSource F ⟶ E.total} (C : RegularChart E.total base σ)
    (j : T ⟶ E.total) (h : Γ(T.left, ⊤)) (hU : T.left.basicOpen h ≤ j.left ⁻¹ᵁ C.U)
    (l : σ) : Γ(T.left.basicOpen h, ⊤) :=
  ((T.left.basicOpen h).ι ≫ j.left).appLE C.U ⊤
    (basicChart_le (E := E) C j h hU) (C.coord l)

omit [Fintype σ] in
private theorem basicEval_point [IsAffine T.left] (h : Γ(T.left, ⊤))
    (t : σ → Γ(T.left.basicOpen h, ⊤)) (y : Fin d → ℂ)
    (w : Over.mk (fieldSpecMap F ℂ) ⟶ T)
    (hn : affineExpEval T (fun _ : Fin d → ℂ => w) y h ≠ 0)
    (z : Over.mk (fieldSpecMap F ℂ) ⟶ poleOpen (T := T) h)
    (hz : z ≫ poleInclusion (T := T) h = w) (l : σ) :
    affineBasicEval h t (affineExpEval T (fun _ : Fin d → ℂ => w)) y l =
      sectionValue ⊤ (t l) z.left (by trivial) := by
  let v : Γ(T.left.basicOpen h, ⊤) →+* ℂ :=
    (Scheme.ΓSpecIso (.of ℂ)).hom.hom.comp z.left.appTop.hom
  have he : (IsLocalization.Away.lift h (isUnit_iff_ne_zero.mpr hn) :
      Γ(T.left.basicOpen h, ⊤) →+* ℂ) = v := by
    refine IsLocalization.ringHom_ext (.powers h) (RingHom.ext fun s => ?_)
    refine (IsLocalization.Away.lift_eq (S := Γ(T.left.basicOpen h, ⊤))
      h (isUnit_iff_ne_zero.mpr hn) s).trans ?_
    change sectionScalar T ℂ s w = sectionScalar (poleOpen (T := T) h) ℂ
      ((poleInclusion (T := T) h).left.appTop s) z
    rw [sectionScalar_pull, hz]
  simp only [affineBasicEval, dite_eq_left hn, he]
  unfold sectionValue
  have happ : z.left.appLE ⊤ ⊤ (show ⊤ ≤ z.left ⁻¹ᵁ ⊤ from le_rfl) = z.left.appTop :=
    Scheme.Hom.appLE_eq_app z.left (U := ⊤)
  rw [happ]
  rfl

theorem basicAgreement [IsAffine T.left]
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {base : fieldSource F ⟶ E.total} (C : RegularChart E.total base σ) (b : fieldRows E.total ℂ)
    (M : (Fin d → ℂ) →L[ℂ] (Fin n → ℂ)) (j : T ⟶ E.total)
    (h : Γ(T.left, ⊤)) (hU : T.left.basicOpen h ≤ j.left ⁻¹ᵁ C.U)
    (y : Fin d → ℂ) (w : Over.mk (fieldSpecMap F ℂ) ⟶ T)
    (hw : w ≫ j = (b + exp (u.symm (M y))).toMul)
    (hn : affineExpEval T (fun _ : Fin d → ℂ => w) y h ≠ 0) (l : σ) :
    chartCoordinates (E := E) exp u C b M y l =
      affineBasicEval h (basicChartSections (E := E) C j h hU)
        (affineExpEval T (fun _ : Fin d → ℂ => w)) y l := by
  obtain ⟨z, hz, _⟩ := existsUnique_polePoint (T := T) h w hn
  have hfac : z.left ≫ (T.left.basicOpen h).ι ≫ j.left =
      (b + exp (u.symm (M y))).toMul.left := by
    rw [← Category.assoc]
    exact congrArg (fun x : Over.mk (fieldSpecMap F ℂ) ⟶ E.total => x.left)
      ((congrArg (fun x => x ≫ j) hz).trans hw)
  have hm : (b + exp (u.symm (M y))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U := by
    rw [← hfac]
    exact basicChart_le (E := E) C j h hU
      (show z.left (⊥ : PrimeSpectrum ℂ) ∈ (⊤ : (poleOpen (T := T) h).left.Opens) from trivial)
  rw [basicEval_point h _ y w hn z hz l]
  simp only [chartCoordinates, dite_eq_left hm, RegularChart.eval, basicChartSections]
  have hval (x x' : Spec (.of ℂ) ⟶ E.total.left) (e : x = x')
      (hx : x (⊥ : PrimeSpectrum ℂ) ∈ C.U) (hx' : x' (⊥ : PrimeSpectrum ℂ) ∈ C.U) :
      sectionValue C.U (C.coord l) x hx = sectionValue C.U (C.coord l) x' hx' := by
    subst x'
    rfl
  have ht := sectionValue_pullLE ((T.left.basicOpen h).ι ≫ j.left) C.U ⊤
    (basicChart_le (E := E) C j h hU) (C.coord l) z.left (by trivial)
  exact (ht.trans (hval _ _ hfac (basicChart_le (E := E) C j h hU
    (show z.left (⊥ : PrimeSpectrum ℂ) ∈ (⊤ : (poleOpen (T := T) h).left.Opens) from trivial))
    hm)).symm

end Q484.FourierCut
