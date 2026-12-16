import Q484.MixedFull.PhysicalColumn

namespace Q484.Mixed
open Q484.Smooth Q484.Arch
variable {F G : Type} [DecidableEq G] {d J : ℕ}

theorem physicalize_register [Zero F] (hJ : 0 < J) (a : G → (Fin d → ℕ) → F) :
    physicalize hJ (physicalRegister J a) = physicalRegister J a := by
  apply Matrix.ext
  intro i j
  refine physicalRegister_pair J (physicalColumn hJ (physicalRegister J a)) a i j
    Eq rfl ?_
  intro α hα
  rw [physicalColumn, dite_eq_left hα]
  simp [physicalRegister, shiftedJet, globalJetOrder]

theorem physicalize_idempotent [Zero F] (hJ : 0 < J)
    (A : Matrix (JetIndex d J × G) (JetIndex d J × G) F) :
    physicalize hJ (physicalize hJ A) = physicalize hJ A :=
  physicalize_register hJ (physicalColumn hJ A)

theorem physicalize_ideal (hJ : 0 < J) (ψ : G → ℂ) (w : Fin d → ℂ) :
    physicalize hJ (globalShiftLetter J ψ w) = globalShiftLetter J ψ w :=
  physicalize_register hJ (stationJetCoeff ψ (fun _ => w))

end Q484.Mixed
