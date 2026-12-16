import Q484.Signed.KummerDualBase

namespace Q484.Signed

theorem pt_extend {C H : Type*} [AddCommGroup C] [AddCommGroup H]
    (f : C →+ H) (χ : KummerChar C) (zero : ∀ x, f x = 0 → χ x = 0) :
    ∃ ψ : KummerChar H, ∀ x, ψ (f x) = χ x := by
  have ex : Function.Exact f.ker.subtype f.rangeRestrict := by
    intro x
    constructor
    · intro h
      exact ⟨⟨x,congrArg Subtype.val h⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact Subtype.ext y.property
  have hs : Function.Surjective f.rangeRestrict := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  have dual := (kummerDualExact f.ker.subtype f.rangeRestrict
    (fun _ _ e => Subtype.ext e) ex hs).2.1
  obtain ⟨η,he⟩ := (dual χ).mp (AddMonoidHom.ext fun x => zero x.val x.property)
  have surj : Function.Surjective (kummerPull f.range.subtype) :=
    CharacterModule.dual_surjective_of_injective f.range.subtype.toIntLinearMap
      (fun _ _ e => Subtype.ext e)
  obtain ⟨ψ,rfl⟩ := surj η
  exact ⟨ψ, fun x => DFunLike.congr_fun he x⟩

theorem pt_orthogonal {C H J G R : Type*} [AddCommGroup C] [AddCommGroup H]
    [CommRing R] [AddCommGroup J] [Module R J] [AddCommGroup G] [Module R G]
    (relaxed : C →+ H) (tate : J →+ KummerChar H)
    (col : J →ₗ[R] R) (restriction : G →ₗ[R] J)
    (perfect : Function.Surjective tate)
    (closed : ∀ x : J, (∀ y : H, (∀ z : LinearMap.ker col, tate z.val y = 0) →
      tate x y = 0) → col x = 0)
    (pt : ∀ x : J, (∀ c, tate x (relaxed c) = 0) ↔ ∃ m, restriction m = x)
    (x : J) :
    (∀ c, (∀ z : LinearMap.ker col, tate z.val (relaxed c) = 0) → tate x (relaxed c) = 0) ↔
      ∃ m, col (restriction m) = col x := by
  constructor
  · intro hx
    let ev : H →+ (LinearMap.ker col → AddCircle (1 : ℚ)) :=
      { toFun := fun y z => tate z.val y
        map_zero' := funext fun z => map_zero (tate z.val)
        map_add' := fun y w => funext fun z => map_add (tate z.val) y w }
    obtain ⟨ψ,hψ⟩ := pt_extend (ev.comp relaxed) ((tate x).comp relaxed)
      (fun c hc => hx c (fun z => congrFun hc z))
    obtain ⟨v,hv⟩ := perfect (ψ.comp ev)
    have hcv : col v = 0 := closed v (by
      intro y hy
      rw [hv]
      change ψ (ev y) = 0
      rw [show ev y = 0 from funext hy, map_zero])
    obtain ⟨m,hm⟩ := (pt (x-v)).mp (by
      intro c
      rw [map_sub, AddMonoidHom.sub_apply, hv, sub_eq_zero]
      exact (hψ c).symm)
    exact ⟨m, by rw [hm, map_sub, hcv, sub_zero]⟩
  · rintro ⟨m,hm⟩ c hc
    have hz := hc ⟨x - restriction m, by rw [LinearMap.mem_ker,map_sub,hm,sub_self]⟩
    change tate (x - restriction m) (relaxed c) = 0 at hz
    rwa [map_sub, AddMonoidHom.sub_apply, (pt _).mpr ⟨m,rfl⟩ c, sub_zero] at hz

end Q484.Signed
