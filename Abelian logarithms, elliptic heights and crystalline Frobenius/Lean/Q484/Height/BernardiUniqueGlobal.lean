import Q484.Height.BernardiIndependent
import Q484.Height.Quadratic

namespace Q484.Height

variable {G K : Type*} [AddCommGroup G] [Field K] [CharZero K]

def BernardiNormalized (b h : G → K) : Prop :=
  (∀ A B, h (A+B) + h (A-B) = 2*h A + 2*h B) ∧
  ∃ m : ℕ, 0 < m ∧ ∀ A, h A = b (m • A) / (m : K)^2

theorem BernardiNormalized.unique {b h g : G → K}
    (hh : BernardiNormalized b h) (hg : BernardiNormalized b g) : h = g := by
  obtain ⟨q,m,hm,v⟩ := hh
  obtain ⟨r,n,hn,w⟩ := hg
  exact bernardi_independent b h g m n hm hn v w q r

theorem BernardiNormalized.polar {b h : G → K} (hh : BernardiNormalized b h) :
    (∀ A B, heightPolar h A B = heightPolar h B A) ∧
    (∀ A B D, heightPolar h (A+B) D = heightPolar h A D + heightPolar h B D) ∧
    (∀ A B D, heightPolar h A (B+D) = heightPolar h A B + heightPolar h A D) ∧
    (∀ A, heightPolar h A A = h A) := by
  exact heightPolar_bilinear h (by simpa using bernardi_quad_nsmul h hh.1 0 0) hh.1

theorem bernardi_unique_global (b : G → K)
    (existence : ∃ (m : ℕ) (h : G → K), 0 < m ∧
      (∀ A B, h (A+B) + h (A-B) = 2*h A + 2*h B) ∧
      (∀ A B, heightPolar h A B = heightPolar h B A) ∧
      (∀ A B D, heightPolar h (A+B) D = heightPolar h A D + heightPolar h B D) ∧
      (∀ A B D, heightPolar h A (B+D) = heightPolar h A B + heightPolar h A D) ∧
      (∀ A, heightPolar h A A = h A) ∧
      (∀ A, h A = b (m • A) / (m : K)^2)) :
    ∃! h : G → K, BernardiNormalized b h := by
  obtain ⟨m,h,hm,q,_,_,_,_,v⟩ := existence
  have hh : BernardiNormalized b h := ⟨q,m,hm,v⟩
  exact ⟨h,hh,fun _ hg => BernardiNormalized.unique hg hh⟩

theorem BernardiNormalized.on_subgroup {b h : G → K} (hh : BernardiNormalized b h)
    (S : AddSubgroup G)
    (q : ∀ A B : S, b ↑(A+B) + b ↑(A-B) = 2*b ↑A + 2*b ↑B)
    (A : G) (ha : A ∈ S) : h A = b A := by
  obtain ⟨_,m,hm,v⟩ := hh
  have e : b (m • A) = (m : K)^2 * b A :=
    bernardi_quad_nsmul (fun X : S => b X) q ⟨A,ha⟩ m
  rw [v, e, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.ne'))]

theorem BernardiNormalized.at_multiple {b h : G → K} (hh : BernardiNormalized b h)
    (S : AddSubgroup G)
    (q : ∀ A B : S, b ↑(A+B) + b ↑(A-B) = 2*b ↑A + 2*b ↑B)
    (A : G) (n : ℤ) (hn : n ≠ 0) (ha : n • A ∈ S) :
    h A = b (n • A) / (n : K)^2 := by
  rw [← hh.on_subgroup S q _ ha, bernardi_quad_zsmul h hh.1, mul_comm,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 (Int.cast_ne_zero.mpr hn))]

end Q484.Height
