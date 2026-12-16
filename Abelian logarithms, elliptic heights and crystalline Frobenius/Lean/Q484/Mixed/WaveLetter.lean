import Q484.Local.WaveShear

namespace Q484.Mixed
open Q484.Local Q484.Tensor Q484.Smooth NumberField MvPolynomial
open scoped Classical NumberField
noncomputable section

variable {F G D V : Type} [Field F] {m₀ s₀ : ℕ} {y : ℝ}

def letterPermutation (places : Finset (Ideal (𝓞 F)))
    (π : ↥places → Equiv.Perm (G × D)) (v : Ideal (𝓞 F)) : Equiv.Perm (G × D) :=
  if h : v ∈ places then π ⟨v, h⟩ else 1

def letterRaw (raw : waveDomain m₀ s₀ y → Matrix (G × D) (G × D) (MvPolynomial V F))
    (q : Fin (m₀*s₀) × Bool) (z : ℤ) : Matrix (G × D) (G × D) (MvPolynomial V F) :=
  if h : |z| ≤ (2 : ℤ)^(waveBit (m := m₀) (s := s₀) q) * ⌊y^3/2⌋₊ then raw ⟨(q,z), h⟩ else 0

@[simp] theorem letterPermutation_val (places : Finset (Ideal (𝓞 F)))
    (π : ↥places → Equiv.Perm (G × D)) (v : ↥places) :
    letterPermutation places π v.val = π v := by
  simp [letterPermutation, v.property]

@[simp] theorem letterRaw_val
    (raw : waveDomain m₀ s₀ y → Matrix (G × D) (G × D) (MvPolynomial V F))
    (u : waveDomain m₀ s₀ y) : letterRaw raw u.1.1 u.1.2 = raw u := by
  unfold letterRaw
  rw [dite_eq_left u.property]

theorem wave_letter (places : Finset (Ideal (𝓞 F))) (hne : places.Nonempty)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (σ : ∀ v, F →+* K v) (x : ∀ v, V → K v)
    (π : ↥places → Equiv.Perm (G × D))
    (raw : waveDomain m₀ s₀ y → Matrix (G × D) (G × D) (MvPolynomial V F))
    (original : ∀ v, waveDomain m₀ s₀ y → Matrix (G × D) (G × D) (K v))
    {d : ℕ} {m prec : ℝ}
    (block : ∀ u i j, i.1 ≠ j.1 → raw u i j = 0)
    (h : ∀ v u i j, (raw u i j).totalDegree ≤ d ∧
      ‖(original v u - ((waveShear (π v) (raw u)).map
        (MvPolynomial.map (σ v))).map (eval (x v))) i j‖ ≤
        (2:ℝ)^(-40 * prec) ∧ ‖original v u i j‖ ≤ (2:ℝ)^m) :
    (∀ q z (i j : G × D), i.1 ≠ j.1 → letterRaw raw q z i j = 0) ∧
    (∀ (u : waveDomain m₀ s₀ y) i j, (letterRaw raw u.1.1 u.1.2 i j).totalDegree ≤ d) ∧
    (∀ v : ↥places, ∀ (u : waveDomain m₀ s₀ y) i j,
      ‖(original v u - ((waveShear (letterPermutation places π v.val)
        (letterRaw raw u.1.1 u.1.2)).map (MvPolynomial.map (σ v))).map
          (eval (x v))) i j‖ ≤ (2:ℝ)^(-40 * prec)) ∧
    (∀ v u i j, ‖original v u i j‖ ≤ (2:ℝ)^m) := by
  obtain ⟨w, hw⟩ := hne
  refine ⟨?_, ?_, ?_, fun v u i j => (h v u i j).2.2⟩
  · intro q z i j hij
    unfold letterRaw
    split
    · exact block _ i j hij
    · rfl
  · intro u i j
    rw [letterRaw_val]
    exact (h ⟨w, hw⟩ u i j).1
  · intro v u i j
    rw [letterPermutation_val, letterRaw_val]
    exact (h v u i j).2.1

end
end Q484.Mixed
