import Mathlib

namespace Q473Plus.Volume.Cartier

variable {S : Type} [CommRing S] [Algebra ℂ S] {d : ℕ}

noncomputable def coordinateDerivation
    (B : Module.Basis (Fin d) S (KaehlerDifferential ℂ S)) (j : Fin d) :
    Derivation ℂ S S :=
  (B.coord j).compDer (KaehlerDifferential.D ℂ S)

theorem coordinateDerivation_parameter
    (B : Module.Basis (Fin d) S (KaehlerDifferential ℂ S)) (z : Fin d → S)
    (h : ∀ i, KaehlerDifferential.D ℂ S (z i) = B i) (j k : Fin d) :
    coordinateDerivation B j (z k) = if k = j then 1 else 0 := by
  change B.coord j (KaehlerDifferential.D ℂ S (z k)) = _
  rw [h]
  by_cases he : k = j
  · subst k
    simp
  · simp [he, Ne.symm he]

theorem coordinateDerivation_self
    (B : Module.Basis (Fin d) S (KaehlerDifferential ℂ S)) (z : Fin d → S)
    (h : ∀ i, KaehlerDifferential.D ℂ S (z i) = B i) (j : Fin d) :
    coordinateDerivation B j (z j) = 1 := by
  rw [coordinateDerivation_parameter B z h, if_pos rfl]

theorem coordinateDerivation_other
    (B : Module.Basis (Fin d) S (KaehlerDifferential ℂ S)) (z : Fin d → S)
    (h : ∀ i, KaehlerDifferential.D ℂ S (z i) = B i) (j k : Fin d) (hk : k ≠ j) :
    coordinateDerivation B j (z k) = 0 := by
  rw [coordinateDerivation_parameter B z h, if_neg hk]

end Q473Plus.Volume.Cartier
