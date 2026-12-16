import Q484.Height.BaerFrame

namespace Q484.JointCrystal
open Q484.Height

theorem curve_frame_bad (A : Type) [AddCommGroup A] (N : ℕ)
    [Finite (killedBy N A)] (t : A) :
    Set.Finite {z : A | N • z = t ∨ N • z = 0} := by
  have fibre (b : A) : Set.Finite {z : A | N • z = b} := by
    by_cases h : ∃ x : A, N • x = b
    · obtain ⟨x,hx⟩ := h
      apply (Set.finite_range (fun a : killedBy N A => a.val + x)).subset
      intro z hz
      change N • z = b at hz
      have ha : N • (z - x) = 0 := by rw [smul_sub,hz,hx,sub_self]
      exact ⟨⟨z - x,ha⟩,sub_add_cancel z x⟩
    · apply Set.finite_empty.subset
      exact fun z hz => (h ⟨z,hz⟩).elim
  exact (fibre t).union (fibre 0)

end Q484.JointCrystal
