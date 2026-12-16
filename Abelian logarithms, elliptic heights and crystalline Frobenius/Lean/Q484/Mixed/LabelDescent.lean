import Mathlib

namespace Q484.Mixed

theorem labelDescent {X Y I : Type*} [AddCommGroup X] [AddCommGroup Y] {N : ℕ}
    (i : X →+ Y) (hi : Function.Injective i)
    (cover : ∀ y, N • y = 0 → ∃ x, i x = y)
    (f : (I → ZMod N) →+ Y) (hf : Function.Injective f)
    (full : ∀ y, N • y = 0 → ∃ v, f v = y) :
    ∃ g : (I → ZMod N) →+ X, Function.Injective g ∧
      (∀ v, i (g v) = f v) ∧ (∀ x, N • x = 0 → ∃ v, g v = x) := by
  have ht (v : I → ZMod N) : N • f v = 0 := by
    have hv : N • v = 0 := by
      funext j
      change N • v j = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [← map_nsmul, hv, map_zero]
  choose lift hl using fun v => cover (f v) (ht v)
  let g : (I → ZMod N) →+ X :=
    { toFun := lift
      map_zero' := hi (by rw [hl, map_zero, map_zero])
      map_add' := fun v w => hi (by rw [hl, map_add, map_add, hl, hl]) }
  have hg (v) : i (g v) = f v := hl v
  refine ⟨g, ?_, hg, ?_⟩
  · intro v w h
    apply hf
    rw [← hg, ← hg, h]
  · intro x hx
    obtain ⟨v, hv⟩ := full (i x) (by rw [← map_nsmul, hx, map_zero])
    exact ⟨v, hi ((hg v).trans hv)⟩

end Q484.Mixed
