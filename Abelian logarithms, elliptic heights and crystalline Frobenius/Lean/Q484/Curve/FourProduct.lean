import Q484.Curve.KernelBaseLimit

namespace Q484.Curve
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000

variable {K : Type} [Field K] {W E : Over (Spec (.of K))} [GrpObj W] [GrpObj E]
  [IsCommMonObj E] (f : W ⟶ E) [IsMonHom f] (L : Type) [Field L] [Algebra K L]
  (p : Fin 5 → (ambientBase W L ⟶ ambientBase E L))
  (hp : IsLimit (Fan.mk (f := fun _ : Fin 5 => ambientBase E L) (ambientBase W L) p))
  (hf : (Over.pullback (fieldSpecMap K L)).map f = ∏ i, p i)
  {T : Over (Spec (.of L))}

include hf in
private theorem comp_five (g : T ⟶ ambientBase W L) :
    g ≫ (Over.pullback (fieldSpecMap K L)).map f =
    (g ≫ p 0) * ∏ j : Fin 4, (g ≫ p j.succ) := by
  let c : (ambientBase W L ⟶ ambientBase E L) →* (T ⟶ ambientBase E L) :=
    { toFun := fun a => g ≫ a
      map_one' := MonObj.comp_one _
      map_mul' := fun a b => MonObj.comp_mul _ a b }
  rw [hf]
  change c (∏ i, p i) = _
  rw [map_prod,Fin.prod_univ_succ]
  rfl

private def completeFive (q : Fin 4 → (T ⟶ ambientBase E L)) :
    Fin 5 → (T ⟶ ambientBase E L) :=
  Fin.cases (motive := fun _ => T ⟶ ambientBase E L) (∏ j, q j)⁻¹ q

include hf in
theorem kernelBase_zero_projection (u : T ⟶ ambientBase (schemeKernel f) L) :
    (u ≫ kernelBaseι f L) ≫ p 0 =
    (∏ j : Fin 4, ((u ≫ kernelBaseι f L) ≫ p j.succ))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← comp_five f L p hf,Category.assoc,kernelBase_comp,MonObj.comp_one]

/-- Completing a four-tuple with the inverse product identifies the base changed
kernel of the trace morphism with the fourth power of the target. -/
def fourProduct :
    IsLimit (Fan.mk (f := fun _ : Fin 4 => ambientBase E L)
      (ambientBase (schemeKernel f) L) (fun j => kernelBaseι f L ≫ p j.succ)) := by
  let lift (s : Fan (fun _ : Fin 4 => ambientBase E L)) :=
    Fan.IsLimit.lift hp (completeFive L s.proj)
  have fac (s : Fan (fun _ : Fin 4 => ambientBase E L)) (i : Fin 5) :
      lift s ≫ p i = completeFive L s.proj i :=
    Fan.IsLimit.fac hp (completeFive L s.proj) i
  have h (s : Fan (fun _ : Fin 4 => ambientBase E L)) :
      lift s ≫ (Over.pullback (fieldSpecMap K L)).map f = (1 : s.pt ⟶ ambientBase E L) := by
    rw [comp_five f L p hf]
    simp only [fac,completeFive,Fin.cases_zero,Fin.cases_succ,inv_mul_cancel]
  refine Fan.IsLimit.mk _ (fun s => kernelBaseLift f L (lift s) (h s)) ?_ ?_
  · intro s j
    change kernelBaseLift f L (lift s) (h s) ≫ kernelBaseι f L ≫ p j.succ = s.proj j
    rw [← Category.assoc,kernelBaseLift_ι,fac]
    rfl
  · intro s m hm
    apply kernelBase_ext f L
    rw [kernelBaseLift_ι]
    apply Fan.IsLimit.hom_ext hp
    intro i
    change (m ≫ kernelBaseι f L) ≫ p i = lift s ≫ p i
    rw [fac]
    have hs (j : Fin 4) : (m ≫ kernelBaseι f L) ≫ p j.succ = s.proj j := by
      rw [Category.assoc]
      exact hm j
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [kernelBase_zero_projection f L p hf]
      simp only [hs,completeFive,Fin.cases_zero]
    · exact hs j

#print axioms fourProduct
end
end Q484.Curve
