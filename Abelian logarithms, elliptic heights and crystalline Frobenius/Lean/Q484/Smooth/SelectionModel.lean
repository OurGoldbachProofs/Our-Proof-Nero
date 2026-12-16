import Q484.Smooth.FullSelection
import Q484.Smooth.WholeWord

namespace Q484.Smooth
open Q484.Compression

set_option maxHeartbeats 2200000 in
theorem selectionModel {k m N H n s J : ℕ} [NeZero N] {Λ F K : Type*}
    [Field K] [Fintype Λ] [DecidableEq Λ] [Fintype F] [DecidableEq F]
    (e : (Fin k → Fin N) ≃ Fin H) (f : (Fin n → Fin N) ↪ F)
    (A : Matrix (Fin J × Λ) F ℂ) (D : Matrix F (Fin J × Λ) ℂ)
    (hda : D * A = 1) (a : Λ → (Fin n → ℤ) →+ ℂ) (b : (Fin n → ℤ) →+ ℂ)
    (hA : ∀ y i, A y (f i) = fullColumn J a b (fun r => (i r).val) y)
    (t : Fin (n*s) × Bool) (u : ℤ) (hm : 0 < m) (hu : u.natAbs < m^k)
    (S : Finset (Finset (Fin k))) (h : Finset.univ ∈ S)
    (q : ↥S → Λ → ℂ × ℂ)
    (hq : q ⟨Finset.univ,h⟩ = phaseDirection a b (Pi.single (gridActive t) 1))
    (σ : K →+* ℂ) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ) :
    let I := (Fin J × Λ) × (Fin k → Fin N)
    let P := selectionAlphabet N S q (fullPhase J)
    let e' := (Equiv.prodComm (Fin J × Λ) (Fin k → Fin N)).trans
      (Equiv.prodCongr e (Equiv.refl (Fin J × Λ)))
    ∃ d : Fin k → ℤ, (∀ j i, (digitFactor m (d j) j i).natAbs ≤ m) ∧
    ∀ (Z : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix I I K)
      (L ε : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix I I ℂ),
      (∀ l, (Z l).map σ = P l + L l + ε l) →
      (∀ l i j, ‖P l i j‖ ≤ B) →
      (∀ l i j, ‖P l i j + ε l i j‖ ≤ B) →
      (∀ l i j, ‖ε l i j‖ ≤ δ) →
      ∃ M : Matrix I I ℂ,
        (distinguishedLift e' (fullWaveTerm f A D t u) - M).rank * N ≤
          H * (Fintype.card (Fin n → Fin N) * u.natAbs +
            (Fintype.card (Fin J × Λ) - Fintype.card (Fin n → Fin N)) * N) +
          k * (Fintype.card I * (2^k * (k*m))) +
            ((digitLetters m d).map fun l => (L l).rank).sum * N ∧
        ∀ i j, ‖M i j - σ (((digitLetters m d).map Z).prod i j)‖ ≤
          (Fintype.card I : ℝ)^(k * (3 * 2^k)) * (k * (3 * 2^k) + 1 : ℕ) *
            B^(k * (3 * 2^k)) * δ := by
  intro I P e'
  obtain ⟨d,hd,hlen,hr⟩ := fullSelection J a b (gridActive t) S h q hq e hm u hu
  refine ⟨d,hd,?_⟩
  intro Z L ε hs ha hb herr
  have hneg (X : Matrix I I ℂ) : (-X).rank ≤ X.rank := by
    simpa only [neg_mul, Matrix.one_mul] using Matrix.rank_mul_le_right (-1 : Matrix I I ℂ) X
  have hrev := (Nat.mul_le_mul_right N (hneg _)).trans hr
  rw [neg_sub] at hrev
  have wh := wholeWord e' f A D hda a b hA t u σ Z P L ε (digitLetters m d)
    B δ hB hδ hs ha hb herr _ hrev
  rw [hlen] at wh
  exact wh

end Q484.Smooth
