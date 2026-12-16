import Q484.Compression.SignedBound
import Q484.Compression.AlphabetBoundary

namespace Q484.Compression

variable {P A W ι J D : Type*} [Fintype P] [Fintype A] [Fintype W] [DecidableEq W]
    [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
    {N k : ℕ}

theorem signed_boundary (G B : W → A → Fin k → ℤ)
    (Δ : W → A → J → ι → ℤ) (n : ι → ℕ) (r size : ℕ)
    (U : Fin k → ℕ) (V : J → ι → ℕ)
    (hU : ∀ w a j, (N - 1) * (G w a j).natAbs + (B w a j).natAbs ≤ U j)
    (hV : ∀ w a j i, (Δ w a j i).natAbs ≤ V j i)
    (p₀ : D × (W × (Fin k → Fin N)))
    (Z : (Fin k → ℤ) → Matrix (P × (D × (W × (Fin k → Fin N))))
      (P × (D × (W × (Fin k → Fin N)))) ℂ)
    (Q : Finset (Fin k) → D × (W × (Fin k → Fin N)) → Matrix P P ℂ)
    (hn : ∀ i, 0 < n i) (l : (Fin k → ℤ) ⊕ Finset (Fin k)) :
    let η := D × (W × (Fin k → Fin N))
    let δ := fun s (p : η) j => ∑ a, signedFrequency G B s p.2.2 p.2.1 a • Δ p.2.1 a j
    let indices := Sum.elim (fun _ : Fin k → ℤ => ({p₀} : Finset η)) (fun _ : Finset (Fin k) => Finset.univ)
    let passive := Sum.elim (fun b => fun _ : η => Z b) (fun s p => markedBlock (Q s p) p)
    let shifts := Sum.elim (fun _ : Fin k → ℤ => fun _ : η => fun _ : J => (0 : ι → ℤ)) δ
    (∑ p ∈ indices l, (∑ j, (paddedExceptions n (shifts l p j) r).card *
      ∏ _t ∈ Finset.univ.erase j, size) * (passive l p).rank) ≤
    (∑ j, (Fintype.card (faceBox n) +
      r * ∑ i, Fintype.card A * ((∏ t, U t) * V j i) * Fintype.card (faceBox n) / n i) *
      ∏ _t ∈ Finset.univ.erase j, size) * Fintype.card (P × η) := by
  intro η δ indices passive shifts
  refine alphabet_boundary n r size (fun j i => Fintype.card A * ((∏ t, U t) * V j i))
    p₀ Z Q δ hn l ?_
  intro s _ p j i
  simp only [δ, Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
  exact signedFrequency_sum_bound G B s p.2.2 p.2.1 (fun a => Δ p.2.1 a j) i U
    (V j i) (hU p.2.1) (fun a => hV p.2.1 a j i)

end Q484.Compression
