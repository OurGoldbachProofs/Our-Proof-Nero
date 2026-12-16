import Q484.Criterion.DiscExtended
import Q484.Upper.TowerAlphabet

namespace Q484.Criterion
open Q484.Smooth Q484.Tensor Q484.Upper Q484.Division NumberField IsDedekindDomain MvPolynomial

theorem discDigitReceiving {T J I V F K : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [Fintype I] (p : ℕ) [Fact p.Prime]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {k m r : ℕ} (slot : T → Fin k ↪ Fin r)
    (Z : (T × ((Fin k → ℤ) ⊕ Finset (Fin k))) × J → Matrix I I F)
    (U₀ : Matrix I I F)
    (P : ↥(primesOverFinset place (𝓞 F)) →
      BoundedAlphabet (T × J) k m → Matrix I I (MvPolynomial V F))
    (x : ∀ w, V → receiveField F p place w) {M δ : ℝ}
    (hp : ∀ w (u : BoundedAlphabet (T × J) k m) i j, localPair M δ
      (algebraMap F (receiveField F p place w) ((Z ((u.1.1,u.2.val),u.1.2) * U₀) i j))
      (eval (x w) (MvPolynomial.map (algebraMap F (receiveField F p place w)) (P w u i j))))
    (t : T) (d : Fin k → ℤ) (hd : ∀ j i, (digitFactor m (d j) j i).natAbs ≤ m) :
    ∀ w, let ρ := algebraMap F (receiveField F p place w)
         ∀ l ∈ (digitLetters m d).map (Prod.mk t), (towerLetter slot l).isLeft = true →
         ∀ j i a, localPair M δ (ρ ((Z (l,j) * U₀) i a))
           (eval (x w) (MvPolynomial.map ρ (boundedExtension m P w (l,j) i a))) := by
  intro w ρ l hl _ j i a
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hl
  exact boundedExtension_localPair m P ρ (x w) w (fun z => Z z * U₀) (hp w)
    t c j (digitLetters_bounded d hd c hc) i a

end Q484.Criterion
