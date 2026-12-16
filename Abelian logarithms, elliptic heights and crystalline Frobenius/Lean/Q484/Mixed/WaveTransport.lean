import Q484.Local.WaveShear
import Q484.Mixed.ClosureField

namespace Q484.Mixed
open Q484.Local MvPolynomial

variable {F C L V G D : Type} [Field F] [NormedField C] [NormedField L]

/-- Descend the two support conditions, degree, approximation error and
entry bound of a mixed wave along an isometric embedding. -/
theorem wave_transport (ρ : C →+* L) (hρ : Isometry ρ)
    (raw : Matrix (G × D) (G × D) (MvPolynomial V F)) (π : Equiv.Perm (G × D))
    (σ : F →+* C) (x : V → C) (original : Matrix (G × D) (G × D) C)
    {σL : F →+* L} {xL : V → L} {originalL : Matrix (G × D) (G × D) L}
    (hσ : ρ.comp σ = σL) (hx : ρ ∘ x = xL) (ho : original.map ρ = originalL)
    {d : ℕ} {δ B : ℝ}
    (h : (∀ i j, i.1 ≠ j.1 → raw i j = 0) ∧
      (∀ i j, (π i).1 ≠ (π j).1 → originalL i j = 0) ∧
      ∀ i j, (raw i j).totalDegree ≤ d ∧
        ‖(originalL - ((waveShear π raw).map (MvPolynomial.map σL)).map
          (eval xL)) i j‖ ≤ δ ∧ ‖originalL i j‖ ≤ B) :
    (∀ i j, i.1 ≠ j.1 → raw i j = 0) ∧
      (∀ i j, (π i).1 ≠ (π j).1 → original i j = 0) ∧
      ∀ i j, (raw i j).totalDegree ≤ d ∧
        ‖(original - ((waveShear π raw).map (MvPolynomial.map σ)).map
          (eval x)) i j‖ ≤ δ ∧ ‖original i j‖ ≤ B := by
  have hn (a : C) : ‖ρ a‖ = ‖a‖ := by
    simpa only [map_zero, dist_zero_right] using hρ.dist_eq a 0
  have he (p : MvPolynomial V F) :
      ρ (eval x (MvPolynomial.map σ p)) = eval xL (MvPolynomial.map σL p) := by
    rw [eval_map, eval_map, eval₂_comp_left, hσ, hx]
  rw [← ho] at h
  obtain ⟨hraw, horig, hb⟩ := h
  refine ⟨hraw, ?_, ?_⟩
  · intro i j hij
    apply ρ.injective
    rw [map_zero]
    exact horig i j hij
  · intro i j
    obtain ⟨hd, herr, hnorm⟩ := hb i j
    refine ⟨hd, ?_, ?_⟩
    · rw [← hn]
      simp only [Matrix.sub_apply, Matrix.map_apply, map_sub, he] at herr ⊢
      exact herr
    · rw [← hn]
      exact hnorm

theorem wave_transport_closure {K : Type} [Field K] [Algebra K F] [Algebra K L]
    (σ : F →ₐ[K] L) (raw : Matrix (G × D) (G × D) (MvPolynomial V F))
    (π : Equiv.Perm (G × D)) (x : V → closureField σ)
    (original : Matrix (G × D) (G × D) (closureField σ))
    {xL : V → L} {originalL : Matrix (G × D) (G × D) L}
    (hx : (closureField σ).val ∘ x = xL)
    (ho : original.map (closureField σ).val = originalL)
    {d : ℕ} {δ B : ℝ}
    (h : (∀ i j, i.1 ≠ j.1 → raw i j = 0) ∧
      (∀ i j, (π i).1 ≠ (π j).1 → originalL i j = 0) ∧
      ∀ i j, (raw i j).totalDegree ≤ d ∧
        ‖(originalL - ((waveShear π raw).map (MvPolynomial.map σ.toRingHom)).map
          (eval xL)) i j‖ ≤ δ ∧ ‖originalL i j‖ ≤ B) :
    (∀ i j, i.1 ≠ j.1 → raw i j = 0) ∧
      (∀ i j, (π i).1 ≠ (π j).1 → original i j = 0) ∧
      ∀ i j, (raw i j).totalDegree ≤ d ∧
        ‖(original - ((waveShear π raw).map (MvPolynomial.map (closureFieldMap σ).toRingHom)).map
          (eval x)) i j‖ ≤ δ ∧ ‖original i j‖ ≤ B := by
  exact wave_transport (closureField σ).val.toRingHom (fun _ _ => rfl) raw π
    (closureFieldMap σ).toRingHom x original (σL := σ.toRingHom) (by ext; rfl) hx ho h

end Q484.Mixed
