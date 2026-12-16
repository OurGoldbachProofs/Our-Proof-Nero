import Q484.Crystal.PointWitness

namespace Q484.Crystal
open MvPolynomial

private theorem witness_eval_map {B L : Type*} [CommRing B] [Field L]
    (j : B →+* L) (p : Bool → B) (F : MvPolynomial Bool B) :
    j (eval p F) = eval (j ∘ p) (MvPolynomial.map j F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ h₁ h₂ => simp only [map_add,h₁,h₂]
  | mul_X _ i h => simp only [map_mul,map_X,eval_X,Function.comp_apply,h]

private theorem witness_equation {B L : Type*} [CommRing B] [Field L]
    (j : B →+* L) (hj : Function.Injective j) (W : WeierstrassCurve B)
    (p : Bool → B) (h : (W.map j).toAffine.Equation (j (p false)) (j (p true))) :
    W.toAffine.Equation (p false) (p true) := by
  rw [WeierstrassCurve.Affine.equation_iff] at h ⊢
  apply hj
  simp only [map_add,map_mul,map_pow]
  exact h

/-- The inverse values are chosen before constructing the model. Every
model containing these elements retains the two distinct images. -/
theorem curve_witness_lift (k : Type*) [Field k] {L : Type*} [Field L]
    [Algebra (Polynomial k) L] (W : WeierstrassCurve L)
    (P Q : Bool → MvPolynomial Bool L) (p q : Bool → L)
    (hp : W.toAffine.Equation (p false) (p true))
    (hq : W.toAffine.Equation (q false) (q true))
    (dp : ∀ i, eval p (Q i) ≠ 0) (dq : ∀ i, eval q (Q i) ≠ 0)
    (d : eval p (P false) * eval q (Q false) - eval q (P false) * eval p (Q false) ≠ 0) :
    ∃ s : Finset L, ∀ B : Subalgebra (Polynomial k) L, (∀ x ∈ s, x ∈ B) →
      ∀ (W' : WeierstrassCurve B) (P' Q' : Bool → MvPolynomial Bool B),
        W'.map B.val.toRingHom = W →
        (∀ i, MvPolynomial.map B.val.toRingHom (P' i) = P i) →
        (∀ i, MvPolynomial.map B.val.toRingHom (Q' i) = Q i) →
        ∃ p' q' : Bool → B,
          W'.toAffine.Equation (p' false) (p' true) ∧
          W'.toAffine.Equation (q' false) (q' true) ∧
          (∀ i, IsUnit (eval p' (Q' i))) ∧ (∀ i, IsUnit (eval q' (Q' i))) ∧
          IsUnit (eval p' (P' false) * eval q' (Q' false) -
            eval q' (P' false) * eval p' (Q' false)) := by
  classical
  let D := eval p (P false) * eval q (Q false) - eval q (P false) * eval p (Q false)
  let s := Finset.univ.image p ∪ Finset.univ.image q ∪
    Finset.univ.image (fun i => (eval p (Q i))⁻¹) ∪
    Finset.univ.image (fun i => (eval q (Q i))⁻¹) ∪ {D⁻¹}
  refine ⟨s,fun B hs W' P' Q' hW hP hQ => ?_⟩
  let j := B.val.toRingHom
  have hj : Function.Injective j := Subtype.val_injective
  let p' : Bool → B := fun i => ⟨p i,hs _ (by
    simp only [s,Finset.mem_union]; exact .inl (.inl (.inl (.inl
      (Finset.mem_image_of_mem p (Finset.mem_univ i))))) )⟩
  let q' : Bool → B := fun i => ⟨q i,hs _ (by
    simp only [s,Finset.mem_union]; exact .inl (.inl (.inl (.inr
      (Finset.mem_image_of_mem q (Finset.mem_univ i))))) )⟩
  have unit (b : B) (v : L) (h : j b = v) (hv : v ≠ 0) (hin : v⁻¹ ∈ s) : IsUnit b := by
    let a : B := ⟨v⁻¹,hs _ hin⟩
    have he : b * a = 1 := by
      apply hj
      rw [map_mul,map_one,h]
      exact mul_inv_cancel₀ hv
    exact ⟨⟨b,a,he,(mul_comm a b).trans he⟩,rfl⟩
  have ep : j ∘ p' = p := rfl
  have eq : j ∘ q' = q := rfl
  change W'.map j = W at hW
  change ∀ i, MvPolynomial.map j (P' i) = P i at hP
  change ∀ i, MvPolynomial.map j (Q' i) = Q i at hQ
  refine ⟨p',q',witness_equation j hj W' p' ?_,witness_equation j hj W' q' ?_,?_,?_,?_⟩
  · rw [hW]; exact hp
  · rw [hW]; exact hq
  · intro i
    refine unit _ _ ?_ (dp i) ?_
    · rw [witness_eval_map,ep,hQ]
    · simp only [s,Finset.mem_union]
      exact .inl (.inl (.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
  · intro i
    refine unit _ _ ?_ (dq i) ?_
    · rw [witness_eval_map,eq,hQ]
    · simp only [s,Finset.mem_union]
      exact .inl (.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  · refine unit _ D ?_ d (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    simp only [map_sub,map_mul,witness_eval_map,ep,eq,hP,hQ,D]

end Q484.Crystal
