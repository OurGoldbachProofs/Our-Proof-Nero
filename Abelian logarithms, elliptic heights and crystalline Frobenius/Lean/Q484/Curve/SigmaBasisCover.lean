import Q484.Curve.FieldEndBasis
import Q484.Curve.FieldEndLog
import Q484.Rank.PolarKernel

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj
attribute [local instance] fieldPointModule endTensorModule endTensorTower
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {m : ℕ} (A : AbelianVariety F)

private theorem sigmaBasisZero (x : ℚ ⊗[ℤ] A.points) :
    (0 : ℚ ⊗[ℤ] fieldEndRing A F) • x = 0 := by
  have hz := add_smul (0 : ℚ ⊗[ℤ] fieldEndRing A F) 0 x
  rw [zero_add] at hz
  exact (add_left_cancel ((add_zero _).trans hz)).symm

private def sigmaBasisSpace (w : Fin m → A.points) : Submodule ℚ (ℚ ⊗[ℤ] A.points) where
  carrier := {x | ∃ u : Fin m → ℚ ⊗[ℤ] fieldEndRing A F,
    (∑ i, u i • rationalTensor A.points (w i)) = x}
  zero_mem' := ⟨fun _ => 0, Finset.sum_eq_zero fun i _ =>
    sigmaBasisZero A (rationalTensor A.points (w i))⟩
  add_mem' := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨fun i => u i + v i, by simp only [add_smul,Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro q _ ⟨u,rfl⟩
    exact ⟨fun i => q • u i, by simp only [smul_assoc,Finset.smul_sum]⟩

private theorem sigmaBasisSingle (w : Fin m → A.points) (i : Fin m)
    (f : A.variety ⟶ A.variety) [IsMonHom f] :
    rationalTensor A.points (mapPoints A A f (w i)) ∈ sigmaBasisSpace A w := by
  let s := rationalTensor (fieldEndRing A F) (fieldEnd A F f)
  refine ⟨Pi.single i s,?_⟩
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
    exact (fieldEndActs A F f (w i)).symm
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    exact sigmaBasisZero A (rationalTensor A.points (w j))
  · simp
variable (B : AbelianVariety k) (iso : A.variety ≅ ambientBase B.variety F)
    [IsMonHom iso.hom] [IsMonHom iso.inv]
    {D : Type*} [DivisionRing D] [Algebra ℚ D]
    (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D) (v : Fin m → B.points)

private theorem sigmaBasisPoint :
    letI := fieldEndBasisModule B F R
    ∀ (P : Basis (Fin m) D (ℚ ⊗[ℤ] B.points)),
    (∀ i, rationalTensor B.points (v i) = P i) →
    ∀ (f : A.variety ⟶ A.variety) [IsMonHom f] (b : B.points),
      rationalTensor A.points (mapPoints A A f (modelInclusion A B iso b)) ∈
        sigmaBasisSpace A (fun i => modelInclusion A B iso (v i)) := by
  letI := fieldEndBasisModule B F R
  intro P hv f _ b
  let w := fun i => modelInclusion A B iso (v i)
  let S := sigmaBasisSpace A w
  let T := rationalLift ((rationalTensor A.points).comp
    ((mapPoints A A f).comp (modelInclusion A B iso)))
  change (rationalTensor A.points).comp ((mapPoints A A f).comp (modelInclusion A B iso)) b ∈ S
  rw [← rationalLift_apply]
  change T (rationalTensor B.points b) ∈ S
  rw [← P.sum_repr (rationalTensor B.points b),map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← hv i]
  let d := R.symm (P.repr (rationalTensor B.points b) i)
  change T (d • rationalTensor B.points (v i)) ∈ S
  obtain ⟨n,hn,s,hs⟩ := rationalTensor_denominator d
  obtain ⟨g,hg,eg⟩ := s.property
  have es : s = fieldEnd B F g := Subtype.ext (AddMonoidHom.ext eg)
  rw [es] at hs
  have sq : fieldEndLift A B iso g ≫ iso.hom = iso.hom ≫ (Over.pullback (fieldSpecMap k F)).map g := by
    rw [fieldEndLift, Category.assoc, Category.assoc, iso.inv_hom_id]
    exact congrArg (fun t => iso.hom ≫ t) (Category.comp_id ((Over.pullback (fieldSpecMap k F)).map g))
  have h : (n : ℚ) • T (d • rationalTensor B.points (v i)) ∈ S := by
    rw [Int.cast_smul_eq_zsmul,← map_zsmul,← smul_assoc,hs,← fieldEndActs]
    unfold T
    rw [rationalLift_apply]
    have eq : mapPoints A A f (modelInclusion A B iso (geomPointHom B B g (v i))) =
        mapPoints A A (fieldEndLift A B iso g ≫ f) (w i) := by
      apply Additive.toMul.injective
      change (modelInclusion A B iso (Additive.ofMul ((v i).toMul ≫ g))).toMul ≫ f =
        (modelInclusion A B iso (v i)).toMul ≫ fieldEndLift A B iso g ≫ f
      rw [← Category.assoc,modelInclusion_natural A B iso A B iso _ g sq]
    simp only [AddMonoidHom.comp_apply,eq]
    exact sigmaBasisSingle A w i (fieldEndLift A B iso g ≫ f)
  have h' := S.smul_mem (n : ℚ)⁻¹ h
  rwa [inv_smul_smul₀ (Int.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)] at h'

theorem sigmaBasisCover :
    letI := fieldEndBasisModule B F R
    ∀ (P : Basis (Fin m) D (ℚ ⊗[ℤ] B.points)),
    (∀ i, rationalTensor B.points (v i) = P i) →
    ∀ (y : A.points) {r t : ℕ} (g : Fin r → A.points)
      (e : Fin r → (A.variety ⟶ A.variety)) [∀ i, IsMonHom (e i)],
      0 < t → Set.range g ⊆ ((modelInclusion A B iso).range : Set A.points) →
      t • y = ∑ i, mapPoints A A (e i) (g i) →
      ∃ u : Fin m → ℚ ⊗[ℤ] fieldEndRing A F,
        (∑ i, u i • rationalTensor A.points (modelInclusion A B iso (v i))) = rationalTensor A.points y := by
  letI := fieldEndBasisModule B F R
  intro P hv y r t g e _ ht hg hy
  let S := sigmaBasisSpace A (fun i => modelInclusion A B iso (v i))
  have h : (t : ℚ) • rationalTensor A.points y ∈ S := by
    rw [Nat.cast_smul_eq_nsmul,← map_nsmul,hy,map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨b,hb⟩ := hg (Set.mem_range_self i)
    rw [← hb]
    exact sigmaBasisPoint A B iso R v P hv (e i) b
  have h' := S.smul_mem (t : ℚ)⁻¹ h
  rw [inv_smul_smul₀ (Nat.cast_ne_zero.mpr ht.ne' : (t : ℚ) ≠ 0)] at h'
  exact h'

end Q484.Curve
