import Mathlib

namespace Q484.Height

variable {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [Field K] [CharZero K]

noncomputable def bernardiExtend (h : H → K) (f : G →+ H) (m : ℤ) (A : G) : K :=
  h (f A) / (m : K)^2

theorem bernardiExtend_quadratic (h : H → K) (f : G →+ H) (m : ℤ)
    (quad : ∀ A B, h (A+B) + h (A-B) = 2*h A + 2*h B) (A B : G) :
    bernardiExtend h f m (A+B) + bernardiExtend h f m (A-B) =
      2*bernardiExtend h f m A + 2*bernardiExtend h f m B := by
  unfold bernardiExtend
  rw [map_add, map_sub, ← add_div, quad]
  ring

theorem bernardi_quad_nsmul (h : H → K)
    (quad : ∀ A B, h (A+B) + h (A-B) = 2*h A + 2*h B) (A : H) (n : ℕ) :
    h (n • A) = (n : K)^2 * h A := by
  have h0 := quad 0 0
  rw [zero_add, sub_zero] at h0
  suffices ∀ k : ℕ, h (k • A) = (k : K)^2 * h A ∧
      h ((k+1) • A) = ((k+1 : ℕ) : K)^2 * h A from (this n).1
  intro k
  induction k with
  | zero =>
    have hz : h 0 = 0 := by
      apply mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0)
      linear_combination -h0
    simp [hz]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have e := quad ((k+1) • A) A
    rw [← succ_nsmul, show (k+1) • A - A = k • A by rw [succ_nsmul, add_sub_cancel_right],
      ih.1, ih.2] at e
    push_cast at e ⊢
    linear_combination e

theorem bernardi_quad_zsmul (h : H → K)
    (quad : ∀ A B, h (A+B) + h (A-B) = 2*h A + 2*h B) (A : H) (n : ℤ) :
    h (n • A) = (n : K)^2 * h A := by
  have hz : h 0 = 0 := by simpa using bernardi_quad_nsmul h quad A 0
  have he (B : H) : h (-B) = h B := by
    have e := quad 0 B
    rw [zero_add, zero_sub, hz] at e
    linear_combination e
  cases n with
  | ofNat k => simpa using bernardi_quad_nsmul h quad A k
  | negSucc k =>
    rw [show Int.negSucc k = -((k+1 : ℕ) : ℤ) by rfl,
      neg_smul, he, natCast_zsmul, bernardi_quad_nsmul h quad]
    rw [Int.cast_neg, Int.cast_natCast, neg_sq]

/-- Any two nonzero multiples entering the same subgroup yield the same normalized value. -/
theorem bernardi_multiple_eq (S : AddSubgroup G) (h : S → K)
    (quad : ∀ A B, h (A+B) + h (A-B) = 2*h A + 2*h B)
    (A : G) (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0)
    (hmA : m • A ∈ S) (hnA : n • A ∈ S) :
    h ⟨m • A,hmA⟩ / (m : K)^2 = h ⟨n • A,hnA⟩ / (n : K)^2 := by
  have e : n • (⟨m • A,hmA⟩ : S) = m • (⟨n • A,hnA⟩ : S) := by
    apply Subtype.ext
    exact smul_comm n m A
  have he := congrArg h e
  rw [bernardi_quad_zsmul h quad, bernardi_quad_zsmul h quad] at he
  apply (div_eq_div_iff (pow_ne_zero 2 (Int.cast_ne_zero.mpr hm))
    (pow_ne_zero 2 (Int.cast_ne_zero.mpr hn))).mpr
  rw [mul_comm, he, mul_comm]

theorem bernardiExtend_eq (S : AddSubgroup G) (h : S → K) (f : G →+ S) (m : ℤ)
    (quad : ∀ A B, h (A+B) + h (A-B) = 2*h A + 2*h B)
    (hf : ∀ A, (f A : G) = m • A) (hm : m ≠ 0)
    (A : G) (n : ℤ) (hn : n ≠ 0) (hnA : n • A ∈ S) :
    bernardiExtend h f m A = h ⟨n • A,hnA⟩ / (n : K)^2 := by
  have hmA : m • A ∈ S := (hf A) ▸ (f A).property
  unfold bernardiExtend
  rw [show f A = ⟨m • A,hmA⟩ from Subtype.ext (hf A)]
  exact bernardi_multiple_eq S h quad A m n hm hn hmA hnA

theorem bernardiExtend_nat_eq (S : AddSubgroup G) (h : S → K) (f : G →+ S) (m : ℕ)
    (quad : ∀ A B, h (A+B) + h (A-B) = 2*h A + 2*h B)
    (hf : ∀ A, (f A : G) = m • A) (hm : m ≠ 0)
    (A : G) (n : ℕ) (hn : n ≠ 0) (hnA : n • A ∈ S) :
    bernardiExtend h f m A = h ⟨n • A,hnA⟩ / (n : K)^2 := by
  simpa using bernardiExtend_eq S h f m quad (by simpa using hf)
    (by exact_mod_cast hm) A n (by exact_mod_cast hn) (by simpa using hnA)

end Q484.Height
