import Q473Plus.Effect.RankCover
namespace Q473Plus.Effect.RankTables
open Module
variable {R L V : Type*} [Ring R] [AddCommGroup L] [Module R L]
    [AddCommGroup V] [Module R V] {r : ℕ}

def splitEquiv (π : L →ₗ[R] V) (t : V →+ L) (ht : ∀ v, π (t v) = v) :
    L ≃+ LinearMap.ker π × V where
  toFun x := (⟨x - t (π x), by rw [LinearMap.mem_ker,map_sub,ht,sub_self]⟩,π x)
  invFun y := y.1.val + t y.2
  left_inv x := sub_add_cancel _ _
  right_inv y := by
    have hy : π y.1.val = 0 := y.1.property
    apply Prod.ext
    · apply Subtype.ext
      change y.1.val + t y.2 - t (π (y.1.val + t y.2)) = y.1.val
      rw [map_add,hy,ht,zero_add,add_sub_cancel_right]
    · exact (map_add π y.1.val (t y.2)).trans (by rw [hy,ht,zero_add])
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      change x + y - t (π (x+y)) = (x - t (π x)) + (y - t (π y))
      rw [map_add,map_add]
      abel
    · exact map_add π x y

universe u v
theorem split_of_surjection {A : Type u} [Ring A] {X Y : Type v}
    [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    (coord : X ≃+ (Fin r → ℤ)) (π : X →ₗ[A] Y)
    (surj : Function.Surjective π) [Module.IsTorsionFree ℤ Y]
    [Nontrivial (LinearMap.ker π)] [Nontrivial Y] :
    Nonempty (SplitData A r X) := by
  letI : Module.Finite ℤ X := Module.Finite.of_surjective
    coord.symm.toAddMonoidHom.toIntLinearMap coord.symm.surjective
  letI : Module.IsTorsionFree ℤ X := by
    apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro a x h
    have g := congrArg coord h
    rw [map_zsmul,map_zero] at g
    exact (smul_eq_zero.mp g).imp_right (fun e => coord.injective (e.trans (map_zero coord).symm))
  let q := π.toAddMonoidHom.toIntLinearMap
  letI : Module.Finite ℤ Y := Module.Finite.of_surjective q surj
  letI : Module.Free ℤ Y := Module.free_of_finite_type_torsion_free'
  letI : Module.Finite ℤ (LinearMap.ker π) :=
    Module.Finite.of_injective (LinearMap.ker π).subtype.toAddMonoidHom.toIntLinearMap
      (LinearMap.ker π).subtype_injective
  letI : Module.Free ℤ (LinearMap.ker π) := Module.free_of_finite_type_torsion_free'
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  have ht (v : Y) : π (s v) = v := LinearMap.congr_fun hs v
  let i := finrank ℤ (LinearMap.ker π)
  let j := finrank ℤ Y
  have hi : 0 < i := (Module.finrank_pos_iff_of_free ℤ _).mpr inferInstance
  have hj : 0 < j := (Module.finrank_pos_iff_of_free ℤ _).mpr inferInstance
  let E := (Module.finBasis ℤ (LinearMap.ker π)).equivFun.toAddEquiv
  let F := (Module.finBasis ℤ Y).equivFun.toAddEquiv
  let H : (Fin r → ℤ) ≃+ (Fin (i+j) → ℤ) :=
    coord.symm.trans ((splitEquiv π s.toAddMonoidHom ht).trans (joint rfl E F))
  have eq : i+j = r := by
    simpa using H.symm.toIntLinearEquiv.finrank_eq
  exact ⟨⟨Y,π,s.toAddMonoidHom,ht,i,j,by omega,by omega,eq,⟨E⟩,⟨F⟩⟩⟩

end Q473Plus.Effect.RankTables


