import Q484.Curve.DiagonalForms
import Q484.Curve.StollDiagonalSections

namespace Q484.Curve
open Module

theorem stollDiagonalRescale {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}
    (t s : L) (z w : Fin n → L) (δ : Derivation k L L) (ht : δ t = 1) (hs : δ s ≠ 0)
    (h : diagonalForms (F := k) t z = diagonalForms (F := k) s w) (j : Fin n) :
    w j = (δ s)⁻¹ * z j := by
  have e := diagonalForms_proj t z δ ht j
  rw [h] at e
  change δ s * ∑ i, (Pi.single i (1 : k) : Fin n → k) j • w i = z j at e
  have e' : δ s * w j = z j := by simpa [Pi.single_apply,ite_smul] using e
  rw [← e',inv_mul_cancel_left₀ hs]

theorem stollDiagonalSectionProj {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}
    (S : Submodule k L) (z : Fin n → L) (hz : ∀ i, z i ∈ S) (j : Fin n) :
    (stollDiagonalPull S z hz (LinearMap.proj j)).val = z j := by
  change ∑ i, (Pi.single i (1 : k) : Fin n → k) j • z i = z j
  simp [Pi.single_apply,ite_smul]

end Q484.Curve
