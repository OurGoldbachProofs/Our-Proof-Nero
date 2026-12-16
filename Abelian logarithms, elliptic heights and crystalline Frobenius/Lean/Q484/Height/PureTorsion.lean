import Q484.Height.VectorTorsion
import Q484.Mixed.Divisible

namespace Q484.Height
variable {J E X L : Type} [AddCommGroup E] [AddCommGroup X] [Field L] [IsAlgClosed L]

def coordinateKilledBy (N : ℕ) (J : Type) (b : killedBy N E ≃+ X) :
    killedBy N (J → E) ≃+ (J → X) where
  toFun z j := b ⟨z.val j,by
    have h : N • z.val = 0 := z.property
    exact congrFun h j⟩
  invFun x := ⟨fun j => (b.symm (x j)).val,by
    change N • (fun j => (b.symm (x j)).val) = 0
    funext j
    exact (b.symm (x j)).property⟩
  left_inv z := by
    apply Subtype.ext
    funext j
    exact congrArg Subtype.val (b.symm_apply_apply
      (⟨z.val j,congrFun (show N • z.val = 0 from z.property) j⟩ : killedBy N E))
  right_inv x := funext fun j => b.apply_symm_apply (x j)
  map_add' z w := by
    funext j
    exact map_add b
      ⟨z.val j,congrFun (show N • z.val = 0 from z.property) j⟩
      ⟨w.val j,congrFun (show N • w.val = 0 from w.property) j⟩

theorem splitTorus_divisible (N : ℕ) (hN : 0 < N) :
    Function.Surjective (fun z : J → Additive Lˣ => N • z) := by
  intro z
  choose y hy using fun j => Q484.Mixed.unit_pow_onto N hN (z j).toMul
  refine ⟨fun j => Additive.ofMul (y j),?_⟩
  funext j
  apply Additive.toMul.injective
  exact hy j

end Q484.Height
