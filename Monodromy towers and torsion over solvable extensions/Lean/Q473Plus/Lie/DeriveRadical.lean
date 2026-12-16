import Mathlib
namespace Q473Plus.Lie

theorem derive_radical {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) (I : Ideal A) (stable : ∀ a ∈ I, D a ∈ I)
    {x : A} (hx : x ∈ I.radical) : D x ∈ I.radical := by
  have aux (k : ℕ) (y : A) (h : x^k * y ∈ I) : D x * y ∈ I.radical := by
    induction k generalizing y with
    | zero =>
      rw [pow_zero,one_mul] at h
      exact Ideal.le_radical (I.mul_mem_left _ h)
    | succ k ih =>
      have h₁ := I.mul_mem_left y (stable _ h)
      have h₂ := I.mul_mem_left (D y) h
      have h₃ : ((k+1 : ℕ) : A) * (x^k * (D x * y^2)) ∈ I := by
        convert I.sub_mem h₁ h₂ using 1
        rw [D.leibniz,D.leibniz_pow,Nat.add_sub_cancel,nsmul_eq_mul]
        simp only [smul_eq_mul]
        ring
      have hu : IsUnit ((k+1 : ℕ) : A) := by
        simpa using (isUnit_iff_ne_zero.mpr (show ((k+1 : ℕ) : K) ≠ 0 by exact_mod_cast
          (Nat.succ_ne_zero k))).map (algebraMap K A)
      obtain ⟨u,hu⟩ := hu
      rw [← hu] at h₃
      have h₄ := I.mul_mem_left (↑u⁻¹ : A) h₃
      rw [← mul_assoc,Units.inv_mul,one_mul] at h₄
      have h₅ := ih _ h₄
      rw [show D x * (D x * y^2) = (D x * y)^2 by ring] at h₅
      obtain ⟨m,hm⟩ := h₅
      exact ⟨2*m,by rw [pow_mul]; exact hm⟩
  obtain ⟨n,hn⟩ := hx
  simpa using aux n 1 (by simpa using hn)

end Q473Plus.Lie
