import Mathlib

namespace Q484.JointCrystal

theorem curveBoxVectorVertical {K G A : Type*} [AddCommGroup K] [AddCommGroup G]
    [AddCommGroup A] (π : G →+ A) (κ : K →+ G) (b : G → K)
    (hi : Function.Injective κ) (hex : ∀ x, π x = 0 → ∃ t, κ t = x)
    (shift : ∀ x, π x ≠ 0 → ∀ t, b (x + κ t) = b x + t) :
    ∃ vertical : G → K, (∀ t, vertical (κ t) = t) ∧
      ∀ u v, π u ≠ 0 → π v = 0 → b (u+v) = b u + vertical v := by
  have left := Function.leftInverse_invFun hi
  refine ⟨Function.invFun κ,left,?_⟩
  intro u v hu hv
  obtain ⟨t,rfl⟩ := hex v hv
  rw [left t,shift u hu]

end Q484.JointCrystal

