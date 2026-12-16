import Q484.Readout.ArchRowHeight
import Q484.Readout.ArchRelabel
import Q484.Readout.GridTube

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Matrix

variable {n N : ℕ} [NeZero N]

def nodeCenterPerm (p : Equiv.Perm (Fin n → ZMod N)) :
    Equiv.Perm (FullGrid (Fin n) N) where
  toFun x := (x.1, p x.2.1, fun j => p (x.2.2 j))
  invFun x := (x.1, p.symm x.2.1, fun j => p.symm (x.2.2 j))
  left_inv x := by simp
  right_inv x := by simp

variable {K L V : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
    [AddCommGroup V] [Module ℂ V] {A : AbelianVariety K} (E : VectorExtension A)
    (ψ : L →ₐ[K] ℂ) (e : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (exp : V →+ fieldRows E.total ℂ) (t : V ≃ₗ[ℂ] (Fin n → ℂ))
    (label : (Fin n → ZMod N) →+ fieldRows E.total L)

theorem nodeCenters_of_relabel (p : Equiv.Perm (Fin n → ZMod N))
    (hp : ∀ v, archPoints E ψ (label v) =
      periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N (p v))
    (x : FullGrid (Fin n) N) (j : Option (Fin n)) :
    restrictPoints E.total (embeddingArrow ψ) (gridBlock 0 label x j) =
      exp (t.symm (gridLog e t 0 (nodeCenterPerm p x) j)) := by
  have hv (v : Fin n → ZMod N) :
      restrictPoints E.total (embeddingArrow ψ) (label v) =
        exp (t.symm ((N : ℂ)⁻¹ • (periodMatrix e t *ᵥ
          (fun i => (((p v) i).val : ℂ))))) := by
    rw [periodMatrix_apply, map_smul, LinearEquiv.symm_apply_apply, ← map_smul]
    refine (hp v).trans ?_
    change exp (e (periodFraction N (fun i => (((p v) i).val : ℤ)))) = _
    apply congrArg exp
    apply congrArg e
    funext i
    simp [periodFraction, div_eq_inv_mul]
  cases j with
  | none =>
    rw [gridBlock, smul_zero, zero_add, gridLog, map_zero, smul_zero, zero_add]
    exact hv x.2.1
  | some j => exact hv (x.2.2 j)

theorem nodeCenters (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (hi : Function.Injective label) :
    ∃ p : Equiv.Perm (Fin n → ZMod N),
      (∀ v, archPoints E ψ (label v) =
        periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N (p v)) ∧
      ∀ x j, restrictPoints E.total (embeddingArrow ψ) (gridBlock 0 label x j) =
        exp (t.symm (gridLog e t 0 (nodeCenterPerm p x) j)) := by
  obtain ⟨g, hg⟩ := archRelabel (N := N) e exp onto ker 0 0 (by simp)
    ((archPoints E ψ).comp label) ((archPoints_injective E ψ).comp hi)
  have hp (v : Fin n → ZMod N) : archPoints E ψ (label v) =
      periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N (g 0 v) := by
    simpa only [smul_zero, zero_add, map_zero, AddMonoidHom.comp_apply] using hg 0 v
  exact ⟨g 0, hp, nodeCenters_of_relabel E ψ e exp t label (g 0) hp⟩

theorem nodeCenterPerm_fullGrid (g : ((Fin n → ZMod N) ≃ₗ[ℤ] (Fin n → ZMod N))) :
    fullGridPerm (AddMonoidHom.id (Fin n → ZMod N)) Function.injective_id
      (fun y _ => ⟨y, rfl⟩) 0 (fun _ : ((Fin n → ZMod N) ≃ₗ[ℤ] (Fin n → ZMod N)) => by simp) g =
      nodeCenterPerm g.toEquiv := by
  let f := AddMonoidHom.id (Fin n → ZMod N)
  have ho : ∀ y, N • y = 0 → ∃ v, f v = y := fun y _ => ⟨y, rfl⟩
  have hf : ∀ a : ((Fin n → ZMod N) ≃ₗ[ℤ] (Fin n → ZMod N)), a • (N • (0 : Fin n → ZMod N)) =
      N • (0 : Fin n → ZMod N) := by simp
  have ht (v : Fin n → ZMod N) : torsionAction f Function.injective_id ho g v = g v :=
    label_torsionAction f Function.injective_id ho g v
  have hs : shiftLabel f ho 0 hf g = 0 := by
    have hh := label_shiftLabel f ho 0 hf g
    simpa [f] using hh
  apply Equiv.ext
  intro x
  rw [fullGridPerm_apply, gridPerm_apply, hs, smul_zero, add_zero, ht]
  exact congrArg (fun r => (x.1, g x.2.1, r)) (funext fun j => ht (x.2.2 j))

include t in
theorem nodeCenters_relabel (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (hi : Function.Injective label) :
    ∃ g : ((Fin n → ZMod N) ≃ₗ[ℤ] (Fin n → ZMod N)), ∀ v,
      archPoints E ψ (label v) = periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N (g v) := by
  obtain ⟨p, hp, _⟩ := nodeCenters E ψ e exp t label onto ker hi
  let H := exp.comp e.toLinearMap.toAddMonoidHom
  have he (v) : periodMap H N ker (p v) = archPoints E ψ (label v) := (hp v).symm
  have hadd (u v) : p (u + v) = p u + p v := by
    apply periodMap_injective H ker N
    rw [he, map_add, map_add, map_add, he, he]
  let pa : (Fin n → ZMod N) ≃+ (Fin n → ZMod N) := { toEquiv := p, map_add' := hadd }
  let g : (Fin n → ZMod N) ≃ₗ[ℤ] (Fin n → ZMod N) :=
    { toEquiv := p
      map_add' := hadd
      map_smul' := fun m v => map_zsmul pa m v }
  exact ⟨g, hp⟩

theorem nodeCenters_fullGrid (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (hi : Function.Injective label) :
    ∃ g : ((Fin n → ZMod N) ≃ₗ[ℤ] (Fin n → ZMod N)), ∀ x j,
      restrictPoints E.total (embeddingArrow ψ) (gridBlock 0 label x j) =
        exp (t.symm (gridLog e t 0
          (fullGridPerm (AddMonoidHom.id (Fin n → ZMod N)) Function.injective_id
            (fun y _ => ⟨y, rfl⟩) 0 (fun _ : ((Fin n → ZMod N) ≃ₗ[ℤ] (Fin n → ZMod N)) => by simp) g x) j)) := by
  obtain ⟨g, hp⟩ := nodeCenters_relabel E ψ e exp t label onto ker hi
  refine ⟨g, ?_⟩
  rw [nodeCenterPerm_fullGrid]
  exact nodeCenters_of_relabel E ψ e exp t label g.toEquiv hp

end Q484.Readout


