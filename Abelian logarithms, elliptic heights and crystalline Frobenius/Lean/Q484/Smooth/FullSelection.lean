import Q484.Smooth.FullPhase
import Q484.Smooth.SelectionWord
import Q484.Smooth.WordConjugate

namespace Q484.Smooth
open Q484.Compression

variable {Λ R : Type*} [Fintype Λ] [DecidableEq Λ] [DecidableEq R]
    {k N H m : ℕ} [NeZero N]

set_option maxHeartbeats 1300000 in
theorem fullSelection (J : ℕ) (a : Λ → (R → ℤ) →+ ℂ) (b : (R → ℤ) →+ ℂ)
    (p : R) (S : Finset (Finset (Fin k))) (h : Finset.univ ∈ S)
    (q : ↥S → Λ → ℂ × ℂ)
    (hq : q ⟨Finset.univ,h⟩ = phaseDirection a b (Pi.single p 1))
    (e : (Fin k → Fin N) ≃ Fin H)
    (hm : 0 < m) (u : ℤ) (hu : u.natAbs < m^k) :
    let e' := (Equiv.prodComm (Fin J × Λ) (Fin k → Fin N)).trans
      (Equiv.prodCongr e (Equiv.refl (Fin J × Λ)))
    ∃ d : Fin k → ℤ, (∀ j i, (digitFactor m (d j) j i).natAbs ≤ m) ∧
      (digitLetters m d).length = k * (3 * 2^k) ∧
      (((digitLetters m d).map (selectionAlphabet N S q (fullPhase J))).prod -
        distinguishedLift e' (fullAction J a b (Pi.single p u))).rank * N ≤
        k * (Fintype.card ((Fin J × Λ) × (Fin k → Fin N)) * (2^k * (k*m))) := by
  intro e'
  obtain ⟨d,hd,hlen,hr⟩ := selectionWord (N := N) S q h (fullPhase J)
    (fullPhase_zero J) (fullPhase_add J) hm u hu
  have eq : u • (Pi.single p 1 : R → ℤ) = Pi.single p u := by
    funext r
    by_cases he : r = p
    · subst r
      simp
    · simp [Pi.single_eq_of_ne he]
  unfold digitAction at hr
  rw [hq,fullPhase_direction,eq,phaseBlock_lift _ e] at hr
  exact ⟨d,hd,hlen,hr⟩

end Q484.Smooth
