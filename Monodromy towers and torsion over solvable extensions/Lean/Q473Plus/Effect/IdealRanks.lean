import Q473Plus.Effect.RightRegular

namespace Q473Plus.Effect.CornerTransport
open Module
variable {R : Type*} [Ring R] {e f : R} {k : ℕ}

theorem encode_injective (D : Coordinates (1 : R) k) : Function.Injective D.encode := by
  intro x y h
  simpa only [D.project,one_mul] using congrArg D.decode h

theorem ideal_basis_rank (D : Coordinates (1 : R) k) (e : R) :
    finrank ℤ (ideal e) ≤ k ∧ Nonempty (ideal e ≃+ (Fin (finrank ℤ (ideal e)) → ℤ)) := by
  let F := (D.encode.comp (ideal e).subtype).toIntLinearMap
  have inj : Function.Injective F := (encode_injective D).comp Subtype.val_injective
  letI : Module.Finite ℤ (ideal e) := Module.Finite.of_injective F inj
  letI : Module.IsTorsionFree ℤ (ideal e) := by
    apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro n x h
    have g := congrArg F h
    rw [map_smul,map_zero] at g
    exact (smul_eq_zero.mp g).imp_right (fun z => inj (z.trans (map_zero F).symm))
  letI : Module.Free ℤ (ideal e) := Module.free_of_finite_type_torsion_free'
  exact ⟨by simpa using LinearMap.finrank_le_finrank_of_injective inj,
    ⟨(Module.finBasis ℤ (ideal e)).equivFun.toAddEquiv⟩⟩

theorem ideal_rank_le (D : Coordinates (1 : R) k)
    (x y : R) (a : ℕ) (ha : 0 < a) (hf : f * x = x) (hyx : y * x = a • e) :
    finrank ℤ (ideal e) ≤ finrank ℤ (ideal f) := by
  let T : ideal e →+ ideal f :=
    { toFun := fun z => ⟨x * z.val,show f * (x * z.val) = x * z.val by rw [← mul_assoc,hf]⟩
      map_zero' := Subtype.ext (mul_zero _)
      map_add' := fun z w => Subtype.ext (mul_add x z.val w.val) }
  have inv (z : ideal e) : y * (T z).val = a • z.val := by
    change y * (x * z.val) = _
    rw [← mul_assoc,hyx,smul_mul_assoc,show e * z.val = z.val from z.property]
  have inj : Function.Injective T := by
    intro z w h
    have eq := congrArg (fun t : ideal f => y * t.val) h
    change y * (T z).val = y * (T w).val at eq
    rw [inv,inv] at eq
    apply Subtype.ext
    apply encode_injective D
    funext i
    have he := congrArg D.encode eq
    rw [map_nsmul,map_nsmul] at he
    have hi := congrFun he i
    simp only [Pi.smul_apply,nsmul_eq_mul] at hi
    exact mul_left_cancel₀ (by positivity : (a : ℤ) ≠ 0) hi
  letI : Module.Finite ℤ (ideal f) := Module.Finite.of_injective
    (D.encode.comp (ideal f).subtype).toIntLinearMap
    ((encode_injective D).comp Subtype.val_injective)
  exact LinearMap.finrank_le_finrank_of_injective (show Function.Injective T.toIntLinearMap from inj)

end Q473Plus.Effect.CornerTransport

