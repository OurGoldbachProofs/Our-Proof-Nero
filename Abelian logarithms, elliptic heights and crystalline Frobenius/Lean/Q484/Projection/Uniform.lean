import Q484.Projection.Bounds

namespace Q484.Projection
variable {F B I σ ι : Type} [Field F] [CommRing B] [Algebra F B] [Fintype I]
  {z : I → B} {t : σ → B} {w : ι → B} {δ : B}

theorem BoundAt.mono [Algebra F ℂ] {D d D' d' : ℕ} {P Q P' Q' : ℝ}
    (h : BoundAt F z t w δ D d P Q) (hD : D ≤ D') (hd : d ≤ d')
    (hp : P ≤ P') (hq : Q ≤ Q') : BoundAt F z t w δ D' d' P' Q' := by
  obtain ⟨hP, hQ, h⟩ := h
  refine ⟨hP.trans hp, hQ.trans hq, ?_⟩
  intro J _ M s c H hH hs
  obtain ⟨p, hdeg, hu, hc, he⟩ := h J M s c H hH hs
  have hn : 0 ≤ Q := zero_le_one.trans hQ
  have hle : P * (H * Q^M) ≤ P' * (H * Q'^M) :=
    mul_le_mul hp (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hq M) hH)
      (by positivity) (hP.trans hp)
  refine ⟨p, hdeg.trans ?_, fun a ha => (hu a ha).trans hle,
    fun k => (hc k).trans hle, he⟩
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add hD (Nat.mul_le_mul_right _ hd)) _) _

theorem SectionBounds.uniform [NumberField F] (h : SectionBounds F z t w δ) :
    ∃ (D d : ℕ) (P Q : ℝ), ∀ ρ : F →+* ℂ, letI := ρ.toAlgebra; BoundAt F z t w δ D d P Q := by
  classical
  have each (ρ : F →+* ℂ) : letI := ρ.toAlgebra; ∃ (D d : ℕ) (P Q : ℝ), BoundAt F z t w δ D d P Q := by
    letI := ρ.toAlgebra
    unfold SectionBounds at h
    exact @h ρ.toAlgebra
  choose D d P Q hh using each
  refine ⟨∑ ρ, D ρ, ∑ ρ, d ρ, ∑ ρ, P ρ, ∑ ρ, Q ρ, fun ρ => ?_⟩
  letI := ρ.toAlgebra
  exact (hh ρ).mono
    (Finset.single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ρ))
    (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ρ))
    (Finset.single_le_sum (f := P) (fun τ _ => (hh τ).1) (Finset.mem_univ ρ))
    (Finset.single_le_sum (f := Q) (fun τ _ => zero_le_one.trans (hh τ).2.1) (Finset.mem_univ ρ))

end Q484.Projection


