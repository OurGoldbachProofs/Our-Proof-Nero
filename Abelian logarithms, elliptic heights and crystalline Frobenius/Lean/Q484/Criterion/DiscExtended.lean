import Q484.Criterion.BoundedExtension
import Q484.PositiveSection.LetterRates

namespace Q484.Criterion
open IsDedekindDomain Q484.Smooth Q484.Tensor Q484.Local Q484.Division Q484.PositiveSection NumberField MvPolynomial

theorem discExtended {T J I V F K : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [Fintype I] (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] {k m degree : ℕ}
    (Z : (T × ((Fin k → ℤ) ⊕ Finset (Fin k))) × J → Matrix I I F)
    (U₀ : Matrix I I F)
    (P : ↥(primesOverFinset place (𝓞 F)) →
      BoundedAlphabet (T × J) k m → Matrix I I (MvPolynomial V F))
    (x : ∀ w, V → receiveField F p place w) (M δ A H : ℝ)
    (hd : ∀ w u i j, (P w u i j).totalDegree ≤ degree)
    (hi : ∀ (v : InfinitePlace F) w u i j e, ‖v.embedding ((P w u i j).coeff e)‖ ≤ A)
    (henv : jointEnvelope (fun z => ∃ w u i j e, (P w u i j).coeff e = z) H)
    (hp : ∀ w (u : BoundedAlphabet (T × J) k m) i j, localPair M δ
      (algebraMap F (receiveField F p place w) ((Z ((u.1.1,u.2.val),u.1.2) * U₀) i j))
      (eval (x w) (MvPolynomial.map (algebraMap F (receiveField F p place w)) (P w u i j)))) :
    let out := boundedExtension m P
    (∀ w u i j, (out w u i j).totalDegree ≤ degree) ∧
    (∀ (v : InfinitePlace F) w u i j e, ‖v.embedding ((out w u i j).coeff e)‖ ≤ max 1 A) ∧
    jointEnvelope (fun z => ∃ w u i j e, (out w u i j).coeff e = z) H ∧
    ∀ w t l j, boundedLetter m l → ∀ i r, localPair M δ
      (algebraMap F (receiveField F p place w) ((Z ((t,l),j) * U₀) i r))
      (eval (x w) (MvPolynomial.map (algebraMap F (receiveField F p place w))
        (out w ((t,l),j) i r))) := by
  intro out
  obtain ⟨hd',hi',henv'⟩ := boundedExtension_bounds m P (fun _ => max 1 A)
    (fun _ => le_trans zero_le_one (le_max_left _ _)) hd
    (fun v w u i j e => (hi v w u i j e).trans (le_max_right _ _)) henv
  exact ⟨hd',hi',henv',fun w => boundedExtension_localPair m P
    (algebraMap F (receiveField F p place w)) (x w) w (fun u => Z u * U₀) (hp w)⟩

end Q484.Criterion

