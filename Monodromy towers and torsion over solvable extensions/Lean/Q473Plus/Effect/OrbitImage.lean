import Q473Plus.Effect.FrameSearch

namespace Q473Plus.Effect.Atlas

theorem orbit_image {P X Z Γ : Type*} {valid : P → Prop} {image : X → Prop}
    {orbit : P → P → Prop} {rel : P → X → Prop}
    (h : OrbitChecks valid image orbit rel)
    (v : Z → P) (ok : ∀ z, valid (v z)) (act : Γ → P → P)
    (stable : ∀ z σ, orbit (act σ (v z)) (v z)) :
    ∃ (S : Set X) (present : S → P) (encode : Z → S),
      (∀ y, valid (present y)) ∧
      (∀ y w, orbit (present y) (present w) → y = w) ∧
      (∀ y σ, orbit (act σ (present y)) (present y)) ∧
      ∀ z w, encode z = encode w ↔ orbit (v z) (v w) := by
  choose x hx using fun z => h.full _ (ok z)
  let S := Set.range x
  choose pre hpre using fun y : S => y.property
  refine ⟨S,fun y => v (pre y),fun z => ⟨x z,z,rfl⟩,fun y => ok _,?_,
    fun y σ => stable _ _,?_⟩
  · intro y w horbit
    apply Subtype.ext
    exact (hpre y).symm.trans (((h.separates _ _ _ _ (hx (pre y)) (hx (pre w))).mpr
      horbit).trans (hpre w))
  · intro z w
    exact Subtype.ext_iff.trans (h.separates _ _ _ _ (hx z) (hx w))

end Q473Plus.Effect.Atlas
