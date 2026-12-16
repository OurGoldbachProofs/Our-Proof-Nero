import Q484.Smooth.FlattenDigits
import Q484.Smooth.PhaseMissing

namespace Q484.Smooth
variable {k N m : ℕ} [NeZero N] {V Y : Type*} [AddCommGroup V] [Module ℂ V]
  [Fintype Y] [DecidableEq Y]

noncomputable def selectionAlphabet (N : ℕ) [NeZero N]
    (S : Finset (Finset (Fin k))) (q : ↥S → V) (T : V → Matrix Y Y ℂ) :=
  blockAlphabet N (fun s : Finset (Fin k) => fun i =>
    T (signedPhase (fun x => ∑ c : ↥S, (∏ j ∈ c.val, x j) • q c) s
      (fun r => (i r).val)))

set_option maxHeartbeats 1200000 in
theorem selectionWord (S : Finset (Finset (Fin k))) (q : ↥S → V)
    (h : Finset.univ ∈ S) (T : V → Matrix Y Y ℂ)
    (ht : T 0 = 1) (ha : ∀ a b, T (a+b) = T a * T b)
    (hm : 0 < m) (u : ℤ) (hu : u.natAbs < m^k) :
    ∃ d : Fin k → ℤ, (∀ j i, (digitFactor m (d j) j i).natAbs ≤ m) ∧
      (digitLetters m d).length = k * (3 * 2^k) ∧
      (((digitLetters m d).map (selectionAlphabet N S q T)).prod -
        digitAction N k (q ⟨Finset.univ,h⟩) T u).rank * N ≤
        k * (Fintype.card (Y × (Fin k → Fin N)) * (2^k * (k*m))) := by
  obtain ⟨g,hg,he⟩ := phase_missing S q h
  have eq : selectionAlphabet N S q T = mixedAlphabet N (q ⟨Finset.univ,h⟩) g T := by
    unfold selectionAlphabet mixedAlphabet
    simp only [he, prodPhase_apply]
  obtain ⟨d,hd,hr⟩ := mixedDigitWord (N := N) (q ⟨Finset.univ,h⟩) g hg T ht ha hm u hu
  refine ⟨d, hd, digitLetters_length m d, ?_⟩
  rw [eq,digitLetters_prod]
  exact hr

end Q484.Smooth
