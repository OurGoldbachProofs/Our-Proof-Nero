import Q484.Spectral.IncidentProduct

namespace Q484.Tensor
open Q484.Spectral

theorem probeSmallSystem {S : Type} [Fintype S] (Q H : OrdinarySystem S)
    (he : ∀ (d : S → ℕ) (V : (∀ i, Fin (d i)) → ℂ),
      Q.value (fun i => Fin (d i)) V = H.value (fun i => Fin (d i)) V)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) :
    Q.value D V = H.value D V := by
  let d := fun i => Fintype.card (D i)
  let e : ∀ i, Fin (d i) ≃ D i := fun i => (Fintype.equivFin (D i)).symm
  exact (Q.relabel (D := fun i => Fin (d i)) (E := D) e V).symm.trans
    ((he d (fun x => V (fun i => e i (x i)))).trans
      (H.relabel (D := fun i => Fin (d i)) (E := D) e V))

end Q484.Tensor
