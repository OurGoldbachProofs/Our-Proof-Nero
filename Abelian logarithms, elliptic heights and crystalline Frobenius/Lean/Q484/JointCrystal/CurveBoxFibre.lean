import Q484.JointCrystal.CurveBoxCocycle

namespace Q484.JointCrystal

theorem curveBoxFibre {J K E V : Type} [Field K] [AddCommGroup E] [AddCommGroup V]
    (i : (J → Additive Kˣ) →+ E) (p : E →+ V)
    (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (x : V) (hx : ∃ y, p y = x) (coord : E → J → K)
    (hn : ∀ y, p y = x → ∀ j, coord y j ≠ 0)
    (he : ∀ y, p y = x → ∀ a j,
      coord (y + i a) j = coord y j * ((a j).toMul : K))
    (z : J → K) (hz : ∀ j, z j ≠ 0) :
    ∃! y : E, p y = x ∧ ∀ j, coord y j = z j := by
  obtain ⟨y,hy⟩ := hx
  let a : J → Additive Kˣ := fun j => Additive.ofMul
    (Units.mk0 (z j / coord y j) (div_ne_zero (hz j) (hn y hy j)))
  have hp : p (y + i a) = x := by rw [map_add, hy, (hex _).mpr ⟨a,rfl⟩, add_zero]
  have hv (j) : coord (y + i a) j = z j := by
    rw [he y hy]
    exact mul_div_cancel₀ _ (hn y hy j)
  refine ⟨y + i a, ⟨hp,hv⟩, ?_⟩
  rintro w ⟨hw,hw'⟩
  obtain ⟨b,hb⟩ := (hex (w-y)).mp (by rw [map_sub, hw, hy, sub_self])
  have h : y + i b = w := by rw [hb]; abel
  have heq : b = a := by
    funext j
    apply Additive.toMul.injective
    apply Units.ext
    apply mul_left_cancel₀ (hn y hy j)
    rw [← he y hy, ← he y hy, h, hw', hv]
  rw [← h, heq]

end Q484.JointCrystal
