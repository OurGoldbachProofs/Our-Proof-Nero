import Q484.Crystal.DefectMinimal
import Q484.Crystal.DefectOrbit

namespace Q484.Crystal

variable {α : Type*} [DecidableEq α] (r : Finset α → ℕ)

/-- Loss from the three independent parameters allowed per class. -/
def periodDefect (s : Finset α) : ℕ := 3 * s.card - r s

variable (bounds : ∀ s, r s ≤ 3 * s.card ∧ 3 * s.card ≤ r s + 1)
    (submod : ∀ s t, r (s ∪ t) + r (s ∩ t) ≤ r s + r t)

include bounds in
theorem defect_binary (s : Finset α) : periodDefect r s = 0 ∨ periodDefect r s = 1 := by
  have := bounds s
  unfold periodDefect
  omega

include bounds submod in
theorem defect_supermodular (s t : Finset α) :
    periodDefect r s + periodDefect r t ≤
      periodDefect r (s ∪ t) + periodDefect r (s ∩ t) := by
  have := submod s t
  have hs := bounds s
  have ht := bounds t
  have hu := bounds (s ∪ t)
  have hi := bounds (s ∩ t)
  have hc := Finset.card_union_add_card_inter s t
  unfold periodDefect
  omega

include bounds submod in
theorem defect_monotone : Monotone (periodDefect r) := by
  intro s t h
  have he : s ∪ (t \ s) = t := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h' => h'.elim (fun hi => h hi) And.left, fun hi => or_iff_not_imp_left.mpr
      (fun hn => ⟨hi,hn⟩)⟩
  have hi : s ∩ (t \ s) = ∅ := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty]
    tauto
  have hx := defect_supermodular r bounds submod s (t \ s)
  rw [he, hi, show periodDefect r ∅ = 0 by simp [periodDefect]] at hx
  omega

include bounds submod in
theorem defect_principal (hex : ∃ s, periodDefect r s = 1) :
    ∃! s, periodDefect r s = 1 ∧ ∀ t, periodDefect r t = 1 ↔ s ⊆ t := by
  apply defect_minimal (fun s => periodDefect r s = 1) _ _ hex
  · intro s t h hs
    have hm := defect_monotone r bounds submod h
    have ht := defect_binary r bounds t
    omega
  · intro s t hs ht
    have hm := defect_supermodular r bounds submod s t
    have hu := defect_binary r bounds (s ∪ t)
    have hi := defect_binary r bounds (s ∩ t)
    omega

variable {G : Type*} [Group G] [MulAction G α]
    (inv : ∀ (g : G) (t : Finset α), r (t.image (fun x => g • x)) = r t)

include inv in
theorem defect_invariant (g : G) (t : Finset α) :
    periodDefect r (t.image (fun x => g • x)) = periodDefect r t := by
  unfold periodDefect
  rw [inv g t, Finset.card_image_of_injective _ (MulAction.injective g)]

include bounds submod inv in
theorem defect_no_orbit (t : Finset α) (ht : ¬ ∃ x : α, ∀ g : G, g • x ∈ t) :
    r t = 3 * t.card := by
  have hb := bounds t
  rcases defect_binary r bounds t with h | h
  · unfold periodDefect at h
    omega
  obtain ⟨s,⟨hs,hgen⟩,_⟩ := defect_principal r bounds submod ⟨t,h⟩
  have hne : s.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    rintro rfl
    simp [periodDefect] at hs
  exact (ht (defect_orbit s (fun u => periodDefect r u = 1) hgen hne
    (fun g u => by rw [defect_invariant r inv g u]) t h)).elim

end Q484.Crystal
