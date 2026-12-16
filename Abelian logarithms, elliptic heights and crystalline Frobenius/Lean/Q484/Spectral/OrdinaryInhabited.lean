import Q484.Spectral.OrdinarySystem

namespace Q484.Spectral

theorem OrdinarySystem.nonempty {S : Type} [Fintype S] (G : OrdinarySystem S) :
    Nonempty S := by
  by_contra h
  have he : (fun _ : S => Bool × Unit) = (fun _ : S => Unit) := by
    funext s
    exact (h ⟨s⟩).elim
  have hb : blockTensor (d := fun _ : S => Unit) (fun _ : Bool => fun _ => (1 : ℂ)) =
      (fun _ => (2 : ℂ)) := by
    funext y
    have hall : ∀ j : Bool, ∀ s : S, (y s).1 = j := fun _ s => (h ⟨s⟩).elim
    unfold blockTensor
    rw [Fintype.sum_bool, if_pos (hall true), if_pos (hall false)]
    norm_num
  have hu : ∀ (d : S → Type) [∀ i, Fintype (d i)], d = (fun _ => Unit) →
      G.value d (fun _ => (2 : ℂ)) = 1 := by
    intro d inst hd
    subst d
    have hi : inst = (fun _ : S => (inferInstance : Fintype Unit)) := Subsingleton.elim _ _
    subst inst
    exact G.unit 2 (by norm_num)
  have ha := G.add (fun _ => Unit) Bool (fun _ => fun _ => (1 : ℂ))
  rw [hb, hu _ he] at ha
  norm_num [G.unit 1 one_ne_zero] at ha

end Q484.Spectral
