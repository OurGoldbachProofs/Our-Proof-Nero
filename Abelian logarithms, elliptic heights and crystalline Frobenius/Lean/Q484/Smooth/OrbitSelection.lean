import Q484.Smooth.OrbitWord
import Q484.Smooth.WordConjugate
import Q484.Smooth.SelectionWord

namespace Q484.Smooth
open Q484.Compression

set_option maxHeartbeats 2600000 in
theorem orbitSelection {H n N s k m : ℕ} [NeZero N] {Y F I K V X W : Type*}
    [AddCommGroup V] [AddCommGroup W] [Module ℂ W]
    [Field K] [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
    [Fintype F] [DecidableEq F] [Fintype X] [DecidableEq X]
    (e : I ≃ Fin H × Y) (f : (Fin n → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ) (hda : D * A = 1)
    (T : V → Matrix Y Y ℂ) (hT : ∀ x y, T (x+y) = T x * T y)
    (p : (Fin n → ℤ) →+ V) (y₀ : Y → ℂ)
    (hA : ∀ y i, A y (f i) = (T (p (fun r => (i r).val))).mulVec y₀ y)
    (t : Fin (n*s) × Bool) (u : ℤ) (hm : 0 < m) (hu : u.natAbs < m^k)
    (S : Finset (Finset (Fin k))) (h : Finset.univ ∈ S) (q : ↥S → W)
    (G : W → Matrix X X ℂ) (hg : G 0 = 1) (hadd : ∀ x y, G (x+y) = G x * G y)
    (C : Matrix I (X × (Fin k → Fin N)) ℂ) (R : Matrix (X × (Fin k → Fin N)) I ℂ)
    (hc : C * R = 1) (hr : R * C = 1)
    (hq : C * digitAction N k (q ⟨Finset.univ,h⟩) G u * R =
      distinguishedLift e (T (p (-(Pi.single (gridActive t) u)))))
    (σ : K →+* ℂ) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ) :
    let P := fun l => C * selectionAlphabet N S q G l * R
    ∃ d : Fin k → ℤ, (∀ j i, (digitFactor m (d j) j i).natAbs ≤ m) ∧
    ∀ (Z : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix I I K)
      (L ε : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix I I ℂ),
      (∀ l, (Z l).map σ = P l + L l + ε l) →
      (∀ l i j, ‖P l i j‖ ≤ B) →
      (∀ l i j, ‖P l i j + ε l i j‖ ≤ B) →
      (∀ l i j, ‖ε l i j‖ ≤ δ) →
      ∃ M : Matrix I I ℂ,
        (distinguishedLift e (fullWaveTerm f A D t u) - M).rank * N ≤
          H * (Fintype.card (Fin n → Fin N) * u.natAbs +
            (Fintype.card Y - Fintype.card (Fin n → Fin N)) * N) +
          k * (Fintype.card (X × (Fin k → Fin N)) * (2^k * (k*m))) +
            ((digitLetters m d).map fun l => (L l).rank).sum * N ∧
        ∀ i j, ‖M i j - σ (((digitLetters m d).map Z).prod i j)‖ ≤
          (Fintype.card I : ℝ)^(k * (3 * 2^k)) * (k * (3 * 2^k) + 1 : ℕ) *
            B^(k * (3 * 2^k)) * δ := by
  intro P
  obtain ⟨d,hd,hlen,hw⟩ := selectionWord (N := N) S q h G hg hadd hm u hu
  refine ⟨d,hd,?_⟩
  intro Z L ε hs ha hb herr
  have hrev := wordConjugate_rank (selectionAlphabet N S q G) C R hc hr (digitLetters m d) _ hw
  rw [hq] at hrev
  have wh := orbitWord e f A D hda T hT p y₀ hA t u σ Z P L ε (digitLetters m d)
    B δ hB hδ hs ha hb herr _ hrev
  rw [hlen] at wh
  exact wh

end Q484.Smooth
