import Q484.Criterion.BoundedAlphabet
import Q484.Local.CoefficientHeight
import Q484.Tensor.LocalPath

namespace Q484.Criterion
open Q484.Smooth Q484.Tensor Q484.Local NumberField MvPolynomial
open scoped Classical

variable {T J W I V F : Type} [Field F] {k : ℕ}
    (m : ℕ) (P : W → BoundedAlphabet (T × J) k m → Matrix I I (MvPolynomial V F))

noncomputable def boundedExtension (w : W)
    (u : (T × ((Fin k → ℤ) ⊕ Finset (Fin k))) × J) : Matrix I I (MvPolynomial V F) :=
  if h : boundedLetter m u.1.2 then P w ((u.1.1,u.2),⟨u.1.2,h⟩) else 0

theorem boundedExtension_apply (w : W) (t : T) (l : (Fin k → ℤ) ⊕ Finset (Fin k))
    (j : J) (h : boundedLetter m l) :
    boundedExtension m P w ((t,l),j) = P w ((t,j),⟨l,h⟩) := by
  simp [boundedExtension,h]

theorem boundedExtension_bounds [NumberField F] {degree : ℕ} {H : ℝ}
    (a : InfinitePlace F → ℝ) (ha : ∀ v, 0 ≤ a v)
    (hd : ∀ w u i j, (P w u i j).totalDegree ≤ degree)
    (hi : ∀ (v : InfinitePlace F) w u i j e, ‖v.embedding ((P w u i j).coeff e)‖ ≤ a v)
    (henv : jointEnvelope (fun z => ∃ w u i j e, (P w u i j).coeff e = z) H) :
    (∀ w u i j, (boundedExtension m P w u i j).totalDegree ≤ degree) ∧
    (∀ (v : InfinitePlace F) w u i j e,
      ‖v.embedding ((boundedExtension m P w u i j).coeff e)‖ ≤ a v) ∧
    jointEnvelope (fun z => ∃ w u i j e, (boundedExtension m P w u i j).coeff e = z) H := by
  refine ⟨?_, ?_, ?_⟩
  · intro w u i j
    unfold boundedExtension
    split
    · exact hd _ _ _ _
    · simp
  · intro v w u i j e
    unfold boundedExtension
    split
    · exact hi _ _ _ _ _ _
    · simpa using ha v
  obtain ⟨f,g,hf,hg,hfin,hinf,hcost⟩ := henv
  refine ⟨f,g,hf,hg,?_,?_,hcost⟩
  · rintro v _ ⟨w,u,i,j,e,rfl⟩
    unfold boundedExtension
    split
    · exact hfin v _ ⟨w,_,i,j,e,rfl⟩
    · simpa using (Real.exp_pos (f v)).le
  · rintro v _ ⟨w,u,i,j,e,rfl⟩
    unfold boundedExtension
    split
    · exact hinf v _ ⟨w,_,i,j,e,rfl⟩
    · simpa using (Real.exp_pos (g v)).le

theorem boundedExtension_localPair {K : Type} [NormedField K] (σ : F →+* K) (x : V → K)
    (w : W) (Z : (T × ((Fin k → ℤ) ⊕ Finset (Fin k))) × J → Matrix I I F)
    {M δ : ℝ}
    (hp : ∀ u : BoundedAlphabet (T × J) k m, ∀ i j,
      localPair M δ (σ (Z ((u.1.1,u.2.val),u.1.2) i j))
        (eval x (MvPolynomial.map σ (P w u i j))))
    (t : T) (l : (Fin k → ℤ) ⊕ Finset (Fin k)) (j : J) (hl : boundedLetter m l)
    (i r : I) :
    localPair M δ (σ (Z ((t,l),j) i r))
      (eval x (MvPolynomial.map σ (boundedExtension m P w ((t,l),j) i r))) := by
  rw [boundedExtension_apply m P w t l j hl]
  exact hp ((t,j),⟨l,hl⟩) i r

end Q484.Criterion
