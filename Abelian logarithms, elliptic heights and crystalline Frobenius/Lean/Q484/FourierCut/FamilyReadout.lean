import Q484.FourierCut.FamilyLocal
import Q484.FourierCut.FamilyCount
import Q484.FourierCut.FamilyCenter
import Q484.FourierCut.FamilyCompact
import Q484.FourierCut.FamilyMargin
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.FourierCut
open Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}

variable {Idx : Type} [Fintype Idx]
open Q484.Scales

theorem family_readout
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n : ℕ} {σ : Type} [Fintype σ] :
    ∀ (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : A.variety.left ⟶ space Idx K) (i : Idx) (hi : f ⁻¹ᵁ U K i ≠ ⊥)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k) (hn : 0 < n),
    ∃ (B : ℝ) (r : ℕ), 1 ≤ B ∧ ∀ᶠ b : ℕ in atTop, ∀ᶠ j in atTop,
      let N := m j ^ k
      0 < N ∧ ∀ [NeZero N], ∀ a : Fin N,
      ∃ bad : Finset (Fin n → ZMod N),
        bad.card * ⌊smoothR (m j)⌋₊ ^ 40 ≤ Fintype.card (Fin n → ZMod N) ∧
        ∀ x ∉ bad, ∀ z, ‖sectionAt C (C.coord z)
          (exp (((a.val : ℂ)/N) • u) + periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N x)‖ ≤
          B * ((8 * (smoothR (m j)^b)⁻¹)^r)⁻¹ := by
  intro e t u f i hi base C hC m D h k hk hn
  classical
  let F := fun y => projectiveNorm (projectPoint E f (exp (t.symm y))) i
  have he (a : ℝ) : ∃ y, F (familyLift e t u ((a : ℂ),complexify y)) ≠ 0 := by
    obtain ⟨y,hy⟩ := lift_projective_real hexp hs t
      (e.trans t).toLinearMap.toContinuousLinearMap (e.trans t).surjective f i hi (exp ((a : ℂ) • u))
    refine ⟨y,?_⟩
    change projectiveNorm (projectPoint E f
      (exp ((a : ℂ) • u) + exp (t.symm (t (e (complexify y)))))) i ≠ 0 at hy
    unfold F
    rw [familyLift_apply, map_add, map_smul, LinearEquiv.symm_apply_apply, map_add]
    exact hy
  obtain ⟨S,hS,hmem⟩ := family_compact e t u
  obtain ⟨B,r,hB,hb⟩ := family_center_exp hexp t S hS (E.projection.left ≫ f) i C hC
  refine ⟨B,r,hB,?_⟩
  filter_upwards [family_count hn F (projective_local_complex hexp t f i)
    (familyLift e t u) he h hk, family_margin h hk] with b h₁ h₂
  filter_upwards [h₁,h₂] with j hj hm
  intro N
  refine ⟨hm.1,?_⟩
  intro inst a
  have hN : 0 < N := hm.1
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  let v := (a.val : ℝ) / N
  have hv : v ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by unfold v; positivity,(div_le_one hNR).mpr
      (by exact_mod_cast a.isLt.le)⟩
  let q := torsionEquiv n N
  let margin := 8 * (smoothR (m j)^b)⁻¹
  let s := Finset.univ.filter (fun x : Fin n → Fin N =>
    F (familyLift e t u ((v : ℂ),complexify (gridPoint x))) ≤ margin)
  refine ⟨s.map q.symm.toEmbedding,?_,?_⟩
  · rw [Finset.card_map,Fintype.card_congr q]
    exact hj v hv
  intro x hx z
  have hx' : q x ∉ s := fun h' => hx (Finset.mem_map.mpr ⟨q x,h',q.symm_apply_apply x⟩)
  have hlow : margin ≤ F (familyLift e t u ((v : ℂ),complexify (gridPoint (q x)))) :=
    le_of_not_ge (fun hh => hx' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
  have bound := hb margin hm.2.1 hm.2.2 _ (hmem v hv N (q x)) hlow z
  have hv' : (v : ℂ) = (a.val : ℂ) / N := by unfold v; push_cast; rfl
  unfold q at bound
  rw [hv', familyLift_grid] at bound
  exact bound

end Q484.FourierCut
