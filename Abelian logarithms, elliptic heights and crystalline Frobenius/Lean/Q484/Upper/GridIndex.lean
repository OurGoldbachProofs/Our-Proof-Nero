import Q484.Upper.Chain
import Q484.Smooth.TestStation

namespace Q484.Upper
open Q484.Smooth Q484.Spectral

variable {N s m H d : ℕ}

def gridIndex (w : (Fin (m*s) → Fin 2) ≃ sliceWords m s)
    (e : Fin d ≃ sliceData H m N s) :
    Entry (m*s) d ≃ sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s :=
  let r := (Equiv.prodComm _ _).trans (Equiv.prodCongr e w)
  (sliceIndex (m*s) d).trans (Equiv.prodCongr w (Equiv.prodCongr r r))

theorem gridIndex_exact (w : (Fin (m*s) → Fin 2) ≃ sliceWords m s)
    (e : Fin d ≃ sliceData H m N s) :
    exactTest N s m H ∘ gridIndex w e = identityEntry (m*s) d := by
  funext j
  change (if (e (j.2 1), w (j.1 2)) = (e (j.2 0), w (j.1 1)) then
      (if w (j.1 0) = w (j.1 2) then (1 : ℂ) else 0) else 0) = _
  have equiv : ((j.2 1 = j.2 0 ∧ j.1 2 = j.1 1) ∧ j.1 0 = j.1 2) ↔
      (∀ k, j.1 k = j.1 0) ∧ (∀ k, j.2 k = j.2 0) := by
    constructor
    · rintro ⟨⟨hd, hw⟩, h⟩
      constructor
      · intro k
        fin_cases k
        · rfl
        · exact hw.symm.trans h.symm
        · exact h.symm
      · intro k
        fin_cases k
        · rfl
        · exact hd
    · rintro ⟨h, h'⟩
      exact ⟨⟨h' 1, (h 2).trans (h 1).symm⟩, (h 2).symm⟩
  simp only [Prod.mk.injEq, e.injective.eq_iff, w.injective.eq_iff, identityEntry, ← equiv]
  split_ifs <;> first | rfl | tauto

theorem gridIndex_error (w : (Fin (m*s) → Fin 2) ≃ sliceWords m s)
    (e : Fin d ≃ sliceData H m N s)
    (f : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s → ℂ)
    (δ : ℝ) (h : arrayNorm (f - exactTest N s m H) ≤ δ * arrayNorm (exactTest N s m H)) :
    arrayNorm (f ∘ gridIndex w e - identityEntry (m*s) d) ≤
      δ * arrayNorm (identityEntry (m*s) d) := by
  rw [← gridIndex_exact w e, arrayNorm_comp_equiv]
  exact (arrayNorm_comp_equiv (gridIndex w e) (f - exactTest N s m H)).le.trans h

end Q484.Upper
