import Q484.Spectral.WireLaw
import Q484.Spectral.IncidentProduct

namespace Q484.Spectral
open scoped Classical
open Real

variable {S : Type} [Fintype S] (G : OrdinarySystem S)

theorem OrdinarySystem.singleSite_value (E : S → Type) [∀ i, Fintype (E i)]
    (T : (∀ i, E i) → ℂ) (s : S) (x : ∀ i, E i) (hx : T x ≠ 0)
    (h : ∀ y z, y s = z s → T y = T z) :
    G.value E T = 1 := by
  apply le_antisymm
  · let M : ∀ i, Matrix (E i) Unit ℂ := fun i u _ =>
      if i = s then T (Function.update x i u) else 1
    have he : contractSites M (fun _ => (1 : ℂ)) = T := by
      funext y
      unfold contractSites
      rw [Fintype.sum_unique, mul_one, Finset.prod_eq_single s]
      · simp only [M, ite_true]
        exact h _ _ (Function.update_self _ _ _)
      · intro i _ hi
        simp [M, hi]
      · simp
    rw [← he]
    exact (G.mono E (fun _ => Unit) M (fun _ => 1)).trans (G.unit 1 one_ne_zero).le
  · exact (G.unit (T x) hx).ge.trans (G.pullback_le (D := fun _ => Unit)
      (E := E) (fun i _ => x i) T)

theorem OrdinarySystem.coincidentWire (q : Bool → S) (hq : q false = q true)
    (D : Type) [Fintype D] (hd : 0 < Fintype.card D) :
    G.placed q (fun _ => D) (fun y => wireEnd (y false) (y true)) = 1 := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp hd
  unfold OrdinarySystem.placed
  refine @OrdinarySystem.singleSite_value S _ G (incidenceBasis q (fun _ => D)) ?_
    (incidenceTensor q (fun _ => D) (fun y => wireEnd (y false) (y true)))
    (q false) (fun _ _ => a) ?_ ?_
  · simp [incidenceTensor, incidenceEquiv, wireEnd]
  · intro y z h
    have h' : y (q true) = z (q true) := by rw [← hq]; exact h
    change wireEnd (y (q false) ⟨false, rfl⟩) (y (q true) ⟨true, rfl⟩) =
      wireEnd (z (q false) ⟨false, rfl⟩) (z (q true) ⟨true, rfl⟩)
    rw [h, h']

theorem coincidentWire_law (p : S → ℝ × ℝ) (a : ℝ)
    (q : Bool → S) (hq : q false = q true) (D : Type) [Fintype D]
    (hd : 0 < Fintype.card D) :
    let v := G.placed q (fun _ => D) (fun y => wireEnd (y false) (y true))
    0 < v ∧ a * (log v / log 2) =
      cartesianLength (p (q false)) (p (q true)) * (log (Fintype.card D) / log 2) := by
  simp [G.coincidentWire q hq D hd, hq, cartesianLength]

end Q484.Spectral
