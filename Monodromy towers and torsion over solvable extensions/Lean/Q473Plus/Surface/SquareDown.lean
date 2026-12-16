import Mathlib

namespace Q473Plus.Surface
variable {G : Type*} [Group G]

theorem square_down (sq : ∀ x : G, ∃ y : G, y^2 = x)
    (H : Subgroup G) [H.FiniteIndex] (x : G) (hx : x^2 ∈ H) : x ∈ H := by
  let π := QuotientGroup.mk' H.normalCore
  let S := H.map π
  have surj : Function.Surjective (fun y : G ⧸ H.normalCore => y^2) := by
    intro y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective H.normalCore y
    obtain ⟨u,hu⟩ := sq g
    exact ⟨π u,by change (π u)^2 = π g; rw [← map_pow,hu]⟩
  have inj := Finite.injective_iff_surjective.mpr surj
  have small : Function.Injective (fun y : S => y^2) := by
    intro u v h
    exact Subtype.ext (inj (congrArg Subtype.val h))
  have mem : π x ^ 2 ∈ S := ⟨x^2,hx,map_pow π x 2⟩
  obtain ⟨u,hu⟩ := Finite.injective_iff_surjective.mp small ⟨_,mem⟩
  have eq : u.val = π x := inj (congrArg Subtype.val hu)
  obtain ⟨v,hv,ev⟩ := u.property
  have e : π (v⁻¹*x) = 1 := by rw [map_mul,map_inv,ev,eq,inv_mul_cancel]
  have h := H.normalCore_le ((QuotientGroup.eq_one_iff _).mp e)
  simpa using H.mul_mem hv h

end Q473Plus.Surface
