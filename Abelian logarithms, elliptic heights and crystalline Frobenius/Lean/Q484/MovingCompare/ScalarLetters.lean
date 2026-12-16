import Q484.MovingCompare.GroupedLetters
import Q484.Local.LetterGroupCosts

namespace Q484.MovingCompare
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField

set_option maxHeartbeats 2400000 in
theorem scalar_letters {F G I D S : Type} [Field F] [NumberField F]
    [DecidableEq G] [Fintype G] [DecidableEq D] [Fintype D] [Fintype I] [DecidableEq I]
    (fw : complexBallApproximation F)
    (t : G → ℕ) (T B c : ℕ) (ht : ∀ g, t g ≤ T)
    (r : G → Finset (FinitePlace F))
    (bad : ∀ g, FinitePlace F → Finset (Fin (t g)))
    (bad' : ∀ g, InfinitePlace F → Finset (Fin (t g)))
    (Mf : G → FinitePlace F → ℝ) (Ma : G → InfinitePlace F → ℝ)
    (f : ∀ g, Fin (t g) → FinitePlace F → ℝ) (a : ∀ g, Fin (t g) → InfinitePlace F → ℝ)
    (H : ℝ) (hh : 0 ≤ H)
    (hc : ∀ g l, (bad g l).card ≤ c)
    (hs : ∀ g l, l ∉ r g → bad g l = ∅)
    (htwo : ∀ g (l : FinitePlace F), l ∉ r g → l ((2 : F)^B) = 1)
    (hone : ∀ g l, l ∉ r g → Mf g l = 1)
    (hval : ∀ g (l : FinitePlace F), l ∈ r g → ∃ x : F, x ≠ 0 ∧ l x = Mf g l)
    (hm : ∀ g l, 1 ≤ Mf g l) (hm' : ∀ g l, 0 < Ma g l)
    (hf : ∀ g l, l ∈ r g → Real.log (Mf g l) ≤ ∑ i, f g i l)
    (ha : ∀ g l, Real.log (Ma g l) ≤ ∑ i, a g i l)
    (hrow : ∀ g i, coefficientCost (r g) (f g i) (a g i) ≤ H)
    (hb : ballThreshold F + T * H ≤ B * Real.log 2)
    (idx : I ≃ Σ g, Fin (t g) × D)
    (raw : S → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F)
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (hcinf : ∀ g l, (bad' g l).card ≤ c)
    (block : ∀ g u (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (full : ∀ g (l : FinitePlace F) u i k r, l (raw u g (i,k) (i,r)) ≤ Mf g l)
    (reg : ∀ g (l : FinitePlace F) u i, i ∉ bad g l → ∀ k r,
      l (raw u g (i,k) (i,r)) ≤ (2 : ℝ) ^ b l)
    (full' : ∀ g (l : InfinitePlace F) u i k r,
      ‖l.embedding (raw u g (i,k) (i,r))‖ ≤ Ma g l)
    (reg' : ∀ g (l : InfinitePlace F) u i, i ∉ bad' g l → ∀ k r,
      ‖l.embedding (raw u g (i,k) (i,r))‖ ≤ (2 : ℝ) ^ aa l)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * (((T : ℝ)+1)^c * (((T : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hb₀ : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ q, coefficientCost q b aa ≤ Hbudget)
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax) :
    let Z := fun i => sumGrid idx (raw i)
    let height := (B + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ U : Matrix I I F, (1 - U).rank ≤ (∑ _g : G, c * Fintype.card D) ∧
      jointEnvelope (fun z => ∃ i j k, (Z i * U) j k = z) height ∧
      ∀ {n l length : ℕ} {x budget bound : ℝ} (digits : Fin (n*l) × Bool → ℤ → List S),
        (∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → (digits t u).length ≤ length) →
        ((Fintype.card I : ℝ) * ((2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) + 1)^length ≤ bound →
        (length : ℝ) * height ≤ budget * Real.log 2 →
        Nonempty (WordSize (n := n) (l := l) x (fun i => Z i * U) digits budget bound) := by
  let P := fun u g => (raw u g).map (C : F →+* MvPolynomial Empty F)
  have hc₀ (z : F) (d : Empty →₀ ℕ) : (C z).coeff d = z := by
    have hd : d = 0 := by ext i; exact Empty.elim i
    rw [hd]
    simp
  have hz : (fun u : S => (sumGrid idx (P (id u))).map
      (fun p => p.coeff (0 : Empty →₀ ℕ))) = fun u => sumGrid idx (raw u) := by
    funext u
    rw [sumGrid_map idx (P (id u)) (fun p => p.coeff (0 : Empty →₀ ℕ)) (by simp)]
    apply congrArg (sumGrid idx)
    funext g
    ext i j
    exact hc₀ _ _
  have result := grouped_letters fw t T B c ht r bad bad' Mf Ma f a H hh hc hs htwo hone
    hval hm hm' hf ha hrow hb idx P b aa hcinf
    (fun g u i j h => by simp [P, block g u i j h])
    (fun g l u d i k r => by simpa only [P, Matrix.map_apply, hc₀] using full g l u i k r)
    (fun g l u d i h k r => by simpa only [P, Matrix.map_apply, hc₀] using reg g l u i h k r)
    (fun g l u d i k r => by simpa only [P, Matrix.map_apply, hc₀] using full' g l u i k r)
    (fun g l u d i h k r => by simpa only [P, Matrix.map_apply, hc₀] using reg' g l u i h k r)
    A Hbudget hA hcst hb₀ haa hbudget aMax hmax id (fun _ => (0 : Empty →₀ ℕ))
  rw [hz] at result
  exact result

set_option maxHeartbeats 2400000 in
theorem scalar_letter_costs {F G I D S : Type} [Fintype S] [Field F] [NumberField F]
    [DecidableEq G] [Fintype G] [DecidableEq D] [Fintype D] [Fintype I] [DecidableEq I]
    (fw : complexBallApproximation F)
    (t : G → ℕ) (T B c : ℕ) (ht : ∀ g, t g ≤ T)
    (bad : ∀ g, FinitePlace F → Finset (Fin (t g)))
    (bad' : ∀ g, InfinitePlace F → Finset (Fin (t g)))
    (H : ℝ) (hh : 0 ≤ H)
    (hc : ∀ g l, (bad g l).card ≤ c)
    (hb : ballThreshold F + T * H ≤ B * Real.log 2)
    (idx : I ≃ Σ g, Fin (t g) × D)
    (raw : S → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F)
    (hrow : ∀ g i, jointEnvelope (K := F) (fun z => ∃ u k r, raw u g (i,k) (i,r) = z) H)
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (hcinf : ∀ g l, (bad' g l).card ≤ c)
    (block : ∀ g u (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (reg : ∀ g (l : FinitePlace F) u i, i ∉ bad g l → ∀ k r,
      l (raw u g (i,k) (i,r)) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ g (l : InfinitePlace F) u i, i ∉ bad' g l → ∀ k r,
      ‖l.embedding (raw u g (i,k) (i,r))‖ ≤ (2 : ℝ) ^ aa l)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * (((T : ℝ)+1)^c * (((T : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hb₀ : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ q, coefficientCost q b aa ≤ Hbudget)
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax) :
    let Z := fun i => sumGrid idx (raw i)
    let height := (B + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ U : Matrix I I F, (1 - U).rank ≤ (∑ _g : G, c * Fintype.card D) ∧
      jointEnvelope (fun z => ∃ i j k, (Z i * U) j k = z) height ∧
      ∀ {n l length : ℕ} {x budget bound : ℝ} (digits : Fin (n*l) × Bool → ℤ → List S),
        (∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → (digits t u).length ≤ length) →
        ((Fintype.card I : ℝ) * ((2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) + 1)^length ≤ bound →
        (length : ℝ) * height ≤ budget * Real.log 2 →
        Nonempty (WordSize (n := n) (l := l) x (fun i => Z i * U) digits budget bound) := by
  let P := fun u g => (raw u g).map (C : F →+* MvPolynomial Empty F)
  have hc₀ (z : F) (d : Empty →₀ ℕ) : (C z).coeff d = z := by
    have hd : d = 0 := by ext i; exact Empty.elim i
    rw [hd]
    simp
  have hz : (fun u : S => (sumGrid idx (P (id u))).map
      (fun p => p.coeff (0 : Empty →₀ ℕ))) = fun u => sumGrid idx (raw u) := by
    funext u
    rw [sumGrid_map idx (P (id u)) (fun p => p.coeff (0 : Empty →₀ ℕ)) (by simp)]
    apply congrArg (sumGrid idx)
    funext g
    ext i j
    exact hc₀ _ _
  have hrow' : ∀ g i, jointEnvelope (K := F)
      (fun z => ∃ u k r d, (P u g (i,k) (i,r)).coeff d = z) H := by
    intro g i
    convert hrow g i using 1
    funext z
    apply propext
    constructor
    · rintro ⟨u,k,r,d,h⟩
      exact ⟨u,k,r,by simpa only [P, Matrix.map_apply, hc₀] using h⟩
    · rintro ⟨u,k,r,h⟩
      exact ⟨u,k,r,0,by simpa only [P, Matrix.map_apply, hc₀] using h⟩
  have result := letterGroupCosts fw t T B c ht bad bad' H hh hc hb idx P hrow' b aa hcinf
    (fun g u i j h => by simp [P, block g u i j h])
    (fun g l u d i h k r => by simpa only [P, Matrix.map_apply, hc₀] using reg g l u i h k r)
    (fun g l u d i h k r => by simpa only [P, Matrix.map_apply, hc₀] using reg' g l u i h k r)
    A Hbudget hA hcst hb₀ haa hbudget aMax hmax id (fun _ => (0 : Empty →₀ ℕ))
  rw [hz] at result
  exact result

end Q484.MovingCompare

