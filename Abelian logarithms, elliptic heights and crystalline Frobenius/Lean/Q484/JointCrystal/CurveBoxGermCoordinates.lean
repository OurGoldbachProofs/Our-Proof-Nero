import Mathlib

namespace Q484.JointCrystal
variable {A G H K : Type*} [AddCommGroup A] [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]

theorem curveBoxGermCoordinates (π : G →+ A) (κ : K →+ G) (b : G → K)
    (ki : Function.Injective κ) (sur : Function.Surjective π)
    (ker : ∀ x, π x = 0 ↔ ∃ t, κ t = x)
    (vert : ∀ x t, π x ≠ 0 → b (x+κ t) = b x+t) :
    ∃ c : G → K, (∀ x, π x ≠ 0 → c x = b x) ∧ (∀ t, c (κ t) = t) ∧
      (∀ x t, c (x+κ t) = c x+t) ∧ Function.Bijective (fun x => (π x,c x)) := by
  classical
  let c := fun x => if π x = 0 then Function.invFun κ x else b x
  have k0 (t : K) := (ker (κ t)).mpr ⟨t,rfl⟩
  have ck (t : K) : c (κ t) = t := by
    simp only [c,if_pos (k0 t),Function.leftInverse_invFun ki t]
  have cb (x : G) (hx : π x ≠ 0) : c x = b x := if_neg hx
  have cv (x : G) (t : K) : c (x+κ t) = c x+t := by
    by_cases hx : π x = 0
    · obtain ⟨u,rfl⟩ := (ker x).mp hx
      rw [← map_add,ck,ck]
    rw [cb _ (by rw [map_add,k0,add_zero]; exact hx),cb _ hx,vert x t hx]
  refine ⟨c,cb,ck,cv,?_,?_⟩
  · intro x y e
    obtain ⟨ep,ec⟩ := Prod.mk.inj e
    obtain ⟨t,et⟩ := (ker (y-x)).mp (by rw [map_sub,ep,sub_self])
    have ey : x+κ t = y := by rw [et]; abel
    have eh := cv x t
    rw [ey,ec] at eh
    have ht : t = 0 := add_left_cancel (show c y + t = c y + 0 by rw [← eh,add_zero])
    simpa [ht] using ey
  · rintro ⟨a,u⟩
    obtain ⟨x,hx⟩ := sur a
    refine ⟨x+κ (u-c x),Prod.ext ?_ ?_⟩
    · change π (x+κ (u-c x)) = a
      rw [map_add,k0,add_zero,hx]
    · change c (x+κ (u-c x)) = u
      rw [cv]
      abel

end Q484.JointCrystal
