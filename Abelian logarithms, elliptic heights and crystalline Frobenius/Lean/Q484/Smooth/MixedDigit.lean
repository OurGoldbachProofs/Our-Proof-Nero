import Q484.Smooth.BlockFlatten
import Q484.Smooth.DigitCost
import Q484.Smooth.ProdPhase

namespace Q484.Smooth
variable {k N m : ℕ} [NeZero N] {V Y : Type*} [AddCommGroup V] [Module ℂ V]
  [Fintype Y] [DecidableEq Y]

noncomputable def mixedLetters (v : Fin k → ℤ) :=
  blockFlatten (subsetShift v) Finset.univ.toList

theorem mixedLetters_length (v : Fin k → ℤ) :
    (mixedLetters v).length = 3 * 2^k := by
  simp [mixedLetters, blockFlatten_length, Fintype.card_finset]

noncomputable def mixedAlphabet (N : ℕ) [NeZero N] (q : V)
    (g : Fin k → (Fin k → ℂ) → V) (T : V → Matrix Y Y ℂ) :=
  blockAlphabet N (fun s : Finset (Fin k) => fun i =>
    T (signedPhase (fun x => prodPhase q x + ∑ j, g j x) s (fun r => (i r).val)))

noncomputable def digitAction (N k : ℕ) (q : V) (T : V → Matrix Y Y ℂ) (u : ℤ) :=
  Matrix.blockDiagonal (fun _ : Fin k → Fin N => T ((u : ℂ) • q))

set_option maxHeartbeats 1200000 in
theorem mixedDigit (q : V) (g : Fin k → (Fin k → ℂ) → V)
    (hg : ∀ i, ∀ y z : Fin k → ℂ, (∀ j, j ≠ i → y j = z j) → g i y = g i z)
    (T : V → Matrix Y Y ℂ) (ht : T 0 = 1) (ha : ∀ a b, T (a+b) = T a * T b)
    (v : Fin k → ℤ) (hv : ∀ i, (v i).natAbs ≤ m) :
    (((mixedLetters v).map (mixedAlphabet N q g T)).prod -
      digitAction N k q T (∏ i, v i)).rank * N ≤
      Fintype.card (Y × (Fin k → Fin N)) * (2^k * (k*m)) := by
  have h := mixedTranslate (N := N) v (prodPhase q) g hg T ht ha
  unfold mixedLetters mixedAlphabet digitAction
  rw [blockFlatten_prod, Int.cast_prod]
  simpa only [prodPhase_apply] using h.trans (Nat.mul_le_mul_left _ (digitCost v hv))

set_option maxHeartbeats 1200000 in
theorem mixedDigitWord (q : V) (g : Fin k → (Fin k → ℂ) → V)
    (hg : ∀ i, ∀ y z : Fin k → ℂ, (∀ j, j ≠ i → y j = z j) → g i y = g i z)
    (T : V → Matrix Y Y ℂ) (ht : T 0 = 1) (ha : ∀ a b, T (a+b) = T a * T b)
    (hm : 0 < m) (u : ℤ) (hu : u.natAbs < m^k) :
    ∃ d : Fin k → ℤ, (∀ j i, (digitFactor m (d j) j i).natAbs ≤ m) ∧
      ((List.ofFn (fun j => ((mixedLetters (digitFactor m (d j) j)).map
        (mixedAlphabet N q g T)).prod)).prod - digitAction N k q T u).rank * N ≤
        k * (Fintype.card (Y × (Fin k → Fin N)) * (2^k * (k*m))) := by
  have hz : digitAction N k q T 0 = 1 := by
    simp only [digitAction, Int.cast_zero, zero_smul, ht]
    exact Matrix.blockDiagonal_one
  have hadd (a b : ℤ) : digitAction N k q T (a+b) =
      digitAction N k q T a * digitAction N k q T b := by
    unfold digitAction
    rw [← Matrix.blockDiagonal_mul, Int.cast_add, add_smul, ha]
  obtain ⟨d,_,hd,he,_⟩ := digitTranslate (digitAction N k q T) hz hadd hm u hu
  refine ⟨d, hd, ?_⟩
  rw [← he]
  exact digitProductRank_scaled _ _ (fun j => mixedDigit q g hg T ht ha _ (hd j))

end Q484.Smooth

