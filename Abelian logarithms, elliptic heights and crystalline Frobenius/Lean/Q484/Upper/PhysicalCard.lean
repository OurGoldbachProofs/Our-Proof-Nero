import Q484.Tensor.AssignedFactorsWide
import Q484.Upper.PowerApprox

namespace Q484.Upper
open Q484.Tensor Q484.Spectral

variable {A Y I Ω : Type} [Fintype A] [Fintype Y] [Fintype I] [Fintype Ω]
    {N s d U : ℕ}

theorem physicalBlockCard (hdim : Fintype.card ((Y × A) × I) ≤ 2 ^ N) :
    Fintype.card (Fin (Fintype.card A) × (I × Y)) ≤ 2 ^ N := by
  simp only [Fintype.card_prod, Fintype.card_fin] at hdim ⊢
  refine le_trans (le_of_eq ?_) hdim
  ac_rfl

theorem physicalWidthCard (hbad : Fintype.card Ω ≤ 2 ^ N)
    (hdim : Fintype.card ((Y × A) × I) ≤ 2 ^ N) :
    Fintype.card (AssignedWidth (fun _ : Ω => Fintype.card A)
      (fun _ => I) (fun _ => Y)) ≤ 2 ^ (2 * N) := by
  rw [two_mul, pow_add]
  simp only [AssignedWidth, Fintype.card_sigma, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  exact Nat.mul_le_mul hbad (physicalBlockCard hdim)

theorem physicalEntryCard (hs : s ≤ U) (hd : d ≤ 2 ^ U) :
    Fintype.card (Entry s d) ≤ 2 ^ (5 * U) := by
  simp only [Entry, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  calc
    _ ≤ ((2 : ℕ) ^ U) ^ 3 * (2 ^ U) ^ 2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hs) 3)
        (Nat.pow_le_pow_left hd 2)
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add, show U * 3 + U * 2 = 5 * U by omega]

theorem physicalChainCard (t : ℕ) (hs : s ≤ U) (hd : d ≤ 2 ^ U) :
    Fintype.card (ChainEntries s d t) ≤ 2 ^ (5 * U * t) := by
  change Fintype.card (Fin t → Entry s d) ≤ _
  rw [Fintype.card_fun, Fintype.card_fin, pow_mul (2 : ℕ) (5 * U) t]
  exact Nat.pow_le_pow_left (physicalEntryCard hs hd) t

end Q484.Upper
