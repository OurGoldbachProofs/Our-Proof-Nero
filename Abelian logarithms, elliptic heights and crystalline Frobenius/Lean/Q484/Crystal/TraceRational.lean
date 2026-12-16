import Q484.Crystal.Chord

namespace Q484.Crystal

theorem trace_chord_mem {U : Type*} [Field U] (K : Subfield U)
    (E : WeierstrassCurve.Affine U) (h₁ : E.a₁ ∈ K) (h₂ : E.a₂ ∈ K) (h₃ : E.a₃ ∈ K)
    (x y u v r s : U) (hx : x ∈ K) (hy : y ∈ K) (hu : u ∈ K) (hv : v ∈ K)
    (hne : x ≠ u) (h : chordEquations E x y u v r s) : r ∈ K ∧ s ∈ K := by
  have ha := K.sub_mem hx hu
  have hb := K.sub_mem hy hv
  have hn := sub_ne_zero.mpr hne
  have hr : r ∈ K := by
    have hm := K.div_mem (K.add_mem (K.toSubring.pow_mem hb 2) (K.mul_mem (K.mul_mem h₁ hb) ha))
      (K.toSubring.pow_mem ha 2)
    rw [← h.1,mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)] at hm
    simpa using K.sub_mem (K.sub_mem (K.sub_mem hm hu) hx) h₂
  have hm := K.div_mem (K.mul_mem hb (K.sub_mem hx hr)) ha
  rw [← h.2,mul_div_cancel_right₀ _ hn] at hm
  exact ⟨hr,by simpa using K.sub_mem (K.sub_mem (K.sub_mem hm h₃) (K.mul_mem h₁ hr)) hy⟩

theorem trace_orbit_rational {L U H : Type*} [Field L] [Field U] [Algebra L U]
    [Group H] [MulSemiringAction H U]
    (K : Subfield L) (D : Subfield (LaurentSeries L))
    (coeff : ∀ w ∈ D, ∀ i : ℤ, w.coeff i ∈ K)
    (f : U →ₐ[L] LaurentSeries L)
    (E : WeierstrassCurve.Affine U) (h₁ : f E.a₁ ∈ D) (h₂ : f E.a₂ ∈ D) (h₃ : f E.a₃ ∈ D)
    (x y : U) (hx : f x ∈ D) (hy : f y ∈ D)
    (shift : ∀ a : H, a ≠ 1 → ∃ u v, f u ∈ D ∧ f v ∈ D ∧ x ≠ u ∧
      chordEquations E x y u v (a • x) (a • y)) :
    ∀ a : H, ∀ n, (f (a • x)).coeff n ∈ K ∧ (f (a • y)).coeff n ∈ K := by
  intro a n
  by_cases ha : a = 1
  · subst a
    rw [one_smul,one_smul]
    exact ⟨coeff _ hx n,coeff _ hy n⟩
  obtain ⟨u,v,hu,hv,hne,h⟩ := shift a ha
  have he := trace_chord_mem (D.comap f.toRingHom) E h₁ h₂ h₃ x y u v _ _ hx hy hu hv hne h
  exact ⟨coeff _ he.1 n,coeff _ he.2 n⟩

end Q484.Crystal

