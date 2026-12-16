import Q484.FourierCut.SinglePole
import Q484.FourierCut.ProjectiveRefinement
import Q484.FourierCut.BasicAgreement
import Q484.FourierCut.CompactOn
import Q484.FourierCut.ExpCenters
import Q484.Readout.SectionFlow

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.FourierCut
open Q484.Geometry Q484.Readout Q484.Arch Q484.TangentBase Q484.Tubes
open Q484.Projection.ProjectiveChart Metric
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem family_center
    {F : Type} [Field F] [Algebra F ℂ] {A : AbelianVariety F}
    {E : VectorExtension A} {n d : ℕ} {Idx : Type} [Fintype Idx] {base : fieldSource F ⟶ E.total} {σ : Type} [Fintype σ]
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hx : complexExponential E exp)
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (b : fieldRows E.total ℂ) (M : (Fin d → ℂ) →L[ℂ] (Fin n → ℂ)) (S : Set (Fin d → ℂ)) (hS : IsCompact S)
    (e : E.total.left ⟶ space Idx F) (a : Idx)
    (C : RegularChart E.total base σ) (hC : e ⁻¹ᵁ U F a ≤ C.U) :
    ∃ (B : ℝ) (R : ℕ), 1 ≤ B ∧ ∀ margin : ℝ, 0 < margin → margin ≤ 1 →
      ∀ y ∈ S, margin ≤ projectiveNorm ((b + exp (u.symm (M y))).toMul.left ≫ e) a →
      ∀ l, ‖sectionAt C (C.coord l) (b + exp (u.symm (M y)))‖ ≤ B * (margin ^ R)⁻¹ := by
  classical
  obtain ⟨T,j,mj,ha,ho,hcov,hsub⟩ := projective_refinement (X := E.total) e
  letI := ha
  letI := ho
  obtain ⟨p,idx,K,δ,hk,hcover,hδ,hm,hs,_,_⟩ :=
    compactPiecesOn hx u b M T j (fun x => ⟨x, hcov x⟩) S hS
  let f := fun i : Fin p => (j (idx i)).left ≫ e
  have hf (i : Fin p) : ⊤ ≤ f i ⁻¹ᵁ U F (mj (idx i)) := by
    intro x h
    exact hsub (idx i) (show (j (idx i)).left x ∈ (j (idx i)).left ''ᵁ ⊤ from ⟨x,h,rfl⟩)
  let H := fun i => (f i).appLE (U F (mj (idx i))) ⊤ (hf i)
    (sectionEquiv F (mj (idx i)) (ratio F (mj (idx i)) a))
  have hU (i : Fin p) : (T (idx i)).left.basicOpen (H i) ≤ (j (idx i)).left ⁻¹ᵁ C.U :=
    fun _ h => hC (ratio_open (f i) _ (hf i) a h)
  obtain ⟨lift,hp,B,R,hB,hu⟩ := exists_exponential_cover_centers hx u b M K hk δ hδ
    (fun i => T (idx i)) (fun i => j (idx i)) hm H
    (fun i => basicChartSections (E := E) C (j (idx i)) (H i) (hU i))
    (chartCoordinates (E := E) exp u C b M) hs
    (fun i y _ w hw hn l => basicAgreement (E := E) (exp := exp) u C b M
      (j (idx i)) (H i) (hU i) y w hw hn l)
  refine ⟨B,R,hB,?_⟩
  intro margin hmargin hle y hy hl l
  obtain ⟨i,hxi⟩ := Set.mem_iUnion.mp (hcover hy)
  have hmem : y ∈ cthickening (δ i) (K i) := closedBall_subset_cthickening hxi (δ i) (mem_closedBall_self (hδ i).le)
  have hw' := congrArg (fun z : Over.mk (fieldSpecMap F ℂ) ⟶ E.total => z.left)
    (hp i y (hm i y hmem))
  have he : (lift i y).left ≫ f i = (b + exp (u.symm (M y))).toMul.left ≫ e := by
    unfold f
    rw [← Category.assoc]
    exact congrArg (fun z => z ≫ e) hw'
  have hb := norm_le_local (T (idx i)) (f i) _ (hf i) a (lift i) y
  rw [he] at hb
  have heval : chartCoordinates (E := E) exp u C b M y l =
      sectionAt C (C.coord l) (b + exp (u.symm (M y))) := by
    unfold chartCoordinates sectionAt
    split <;> rfl
  rw [← heval]
  exact hu margin hmargin hle i y hxi (hl.trans hb) l

theorem family_center_exp
    {F : Type} [Field F] [Algebra F ℂ] {A : AbelianVariety F}
    {E : VectorExtension A} {n : ℕ} {Idx : Type} [Fintype Idx] {base : fieldSource F ⟶ E.total} {σ : Type} [Fintype σ]
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hx : complexExponential E exp)
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (S : Set (Fin n → ℂ)) (hS : IsCompact S)
    (e : E.total.left ⟶ space Idx F) (a : Idx)
    (C : RegularChart E.total base σ) (hC : e ⁻¹ᵁ U F a ≤ C.U) :
    ∃ (B : ℝ) (R : ℕ), 1 ≤ B ∧ ∀ margin : ℝ, 0 < margin → margin ≤ 1 →
      ∀ y ∈ S, margin ≤ projectiveNorm ((exp (u.symm y)).toMul.left ≫ e) a →
      ∀ l, ‖sectionAt C (C.coord l) (exp (u.symm y))‖ ≤ B * (margin ^ R)⁻¹ := by
  simpa only [ContinuousLinearMap.id_apply, zero_add] using
    family_center hx u 0 (ContinuousLinearMap.id ℂ (Fin n → ℂ)) S hS e a C hC

end Q484.FourierCut
