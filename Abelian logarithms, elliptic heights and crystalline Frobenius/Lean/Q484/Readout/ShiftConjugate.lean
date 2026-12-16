import Q484.Arch.ShiftedJet

namespace Q484.Readout
open Q484.Arch

variable {X Y F : Type*} {d : ℕ}

def shiftPerm (S : Finset (Fin d → ℕ)) (e : Y ≃ X × ↥S) (Φ : Equiv.Perm X) :
    Equiv.Perm Y :=
  e.trans ((Equiv.prodCongr Φ (Equiv.refl _)).trans e.symm)

variable [DecidableEq X] [Zero F] (S : Finset (Fin d → ℕ)) (e : Y ≃ X × ↥S)
  (Φ p : Equiv.Perm X) (a : X → (Fin d → ℕ) → F)

theorem shiftedJet_conjugate :
    shiftedJet S e p (fun x => a (Φ x)) =
      (shiftedJet S e (Φ.symm.trans (p.trans Φ)) a).submatrix
        (shiftPerm S e Φ) (shiftPerm S e Φ) := by
  ext y x
  simp [shiftedJet, shiftPerm]

theorem shiftedJet_fixed :
    shiftedJet S e p (fun x => a (Φ x)) =
      (shiftedJet S e p a).submatrix
        (shiftPerm S e (p.symm.trans (Φ.trans p))) (shiftPerm S e Φ) := by
  ext y x
  simp [shiftedJet, shiftPerm, Equiv.symm_apply_eq]

end Q484.Readout
