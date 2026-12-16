import Q484.SignedFull.PTOrthogonal

namespace Q484.Signed

theorem pt_dual_quotient {R S B H J G : Type*} [CommRing R]
    [AddCommGroup S] [AddCommGroup B] [AddCommGroup H]
    [AddCommGroup J] [Module R J] [AddCommGroup G] [Module R G]
    [Module R (KummerChar S)] [Module R (KummerChar B)]
    (inc : S →+ B) (loc : B →+ H) (hi : Function.Injective inc)
    (hex : Function.Exact inc loc)
    (k : KummerChar B →ₗ[R] KummerChar S) (hk : ∀ χ, k χ = kummerPull inc χ)
    (tate : J →+ KummerChar H) (perfect : Function.Surjective tate)
    (col : J →ₗ[R] R) (restriction : G →ₗ[R] J)
    (lin : ∀ (r : R) (z : J), kummerPull loc (tate (r • z)) = r • kummerPull loc (tate z))
    (pt : ∀ z, (∀ b, tate z (loc b) = 0) ↔ ∃ m, col (restriction m) = col z) :
    ∃ j : (J ⧸ LinearMap.ker col) →ₗ[R] KummerChar B,
      Function.Exact ((LinearMap.ker col).mkQ.comp restriction) j ∧
      Function.Exact j k ∧ Function.Surjective k := by
  let t : J →ₗ[R] KummerChar B :=
    { toFun := fun z => kummerPull loc (tate z)
      map_add' := fun z w => by rw [map_add,map_add]
      map_smul' := lin }
  have ht (z : J) : t z = 0 ↔ ∃ m, col (restriction m) = col z := by
    rw [← pt z]
    exact ⟨fun h b => DFunLike.congr_fun h b, fun h => AddMonoidHom.ext h⟩
  have hkill : LinearMap.ker col ≤ LinearMap.ker t := by
    intro z hz
    exact (ht z).mpr ⟨0, by rw [map_zero,map_zero,LinearMap.mem_ker.mp hz]⟩
  let q := (LinearMap.ker col).mkQ
  let j := (LinearMap.ker col).liftQ t hkill
  refine ⟨j, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨z,rfl⟩ := (LinearMap.ker col).mkQ_surjective x
    change t z = 0 ↔ ∃ m, q (restriction m) = q z
    rw [ht]
    have same (y : J) : q y = q z ↔ col y = col z := by
      rw [← sub_eq_zero, ← map_sub]
      change Submodule.Quotient.mk (y-z) = (0 : J ⧸ LinearMap.ker col) ↔ _
      rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact exists_congr fun m => (same (restriction m)).symm
  · intro χ
    constructor
    · intro hχ
      rw [hk] at hχ
      obtain ⟨ψ,hψ⟩ := pt_extend loc χ (by
        intro b hb
        obtain ⟨s,rfl⟩ := (hex b).mp hb
        exact DFunLike.congr_fun hχ s)
      obtain ⟨z,rfl⟩ := perfect ψ
      exact ⟨q z,AddMonoidHom.ext hψ⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨z,rfl⟩ := (LinearMap.ker col).mkQ_surjective x
      rw [hk]
      apply AddMonoidHom.ext
      intro s
      change tate z (loc (inc s)) = 0
      rw [(hex _).mpr ⟨s,rfl⟩,map_zero]
  · have surj : Function.Surjective (kummerPull inc) :=
      CharacterModule.dual_surjective_of_injective inc.toIntLinearMap hi
    intro ψ
    obtain ⟨χ,hχ⟩ := surj ψ
    exact ⟨χ,(hk χ).trans hχ⟩

end Q484.Signed
