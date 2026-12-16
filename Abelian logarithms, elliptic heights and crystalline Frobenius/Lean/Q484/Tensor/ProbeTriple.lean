import Q484.Tensor.ProbeWire
import Q484.Spectral.SweepChamber

namespace Q484.Tensor
open Q484.Spectral
open scoped Classical
noncomputable section
variable {X : Type} {r : ℕ} (R : ℕ) (s : Finset X) (n : ℕ) (idx : ↥s ↪ Fin r)

/-- Three identical copies of each binary wire, with identity permutations. -/
def triplePorts (j : Fin 3 × ProbeWire s n) : FixedPorts r R where
  m := 2
  positive := by infer_instance
  sites := {idx j.2.2.val.1,idx j.2.2.val.2}
  cell := fun _ _ _ => Equiv.refl _
  check := fun _ _ _ => Equiv.refl _

theorem triplePorts_card (j : Fin 3 × ProbeWire s n) :
    (triplePorts R s n idx j).sites.card = 2 := by
  simp [triplePorts, idx.injective.ne j.2.2.property]

def tripleChoice (g : Fin r → ℝ) (hg : Function.Injective g) :
    PortChoice (triplePorts R s n idx) g where
  star j := if g (idx j.2.2.val.1) < g (idx j.2.2.val.2) then idx j.2.2.val.2 else idx j.2.2.val.1
  mem j := by simp only [triplePorts]; split <;> simp
  largest j i hi hne := by
    have hn := hg.ne (idx.injective.ne j.2.2.property)
    simp only [triplePorts, Finset.mem_insert, Finset.mem_singleton] at hi
    by_cases h : g (idx j.2.2.val.1) < g (idx j.2.2.val.2)
    · simp only [if_pos h] at hne ⊢
      exact hi.elim (fun he => he.symm ▸ h) (fun he => (hne he).elim)
    · simp only [if_neg h] at hne ⊢
      rcases hi with he | he
      · exact (hne he).elim
      · rw [he]
        exact lt_of_le_of_ne (le_of_not_gt h) hn.symm

theorem triple_wire_sum (m : X → X → ℝ) (hm : ∀ x ∈ s, m x x = 0) :
    (∑ j : Fin 3 × ProbeWire s n, m j.2.2.val.1.val j.2.2.val.2.val) =
      3 * probeWeight s n m := by
  rw [Fintype.sum_prod_type]
  simp only [probe_wire_sum s n m hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]

end
end Q484.Tensor
