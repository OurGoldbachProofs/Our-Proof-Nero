import Q473Plus.Exact.Ordered

namespace Q473Plus.Exact
open Matrix Filter
variable {p m : ℕ} [Fact p.Prime]

/-- Integral changes of basis on both sides leave the minimum unchanged. -/
theorem integralMinimum (k : ℕ) (A D B U V : Matrix (Fin m) (Fin m) ℚ_[p])
    (ua : U*A = 1) (bv : B*V = 1)
    (left : ∀ i j, ‖A i j‖ ≤ 1) (right : ∀ i j, ‖B i j‖ ≤ 1)
    (invLeft : ∀ i j, ‖U i j‖ ≤ 1) (invRight : ∀ i j, ‖V i j‖ ≤ 1)
    {d e : ℚ} (hd : minorMinimum (Fin k) D d)
    (he : minorMinimum (Fin k) (A*D*B) e) : d = e := by
  have fwd := oneSideComparison A D B 1 zero_le_one left right 0 (by simp) hd he
  have eq : U * (A*D*B) * V = D := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,ua,Matrix.one_mul,Matrix.mul_assoc,bv,Matrix.mul_one]
  have rev := oneSideComparison U (A*D*B) V 1 zero_le_one invLeft invRight 0 (by simp) he
    (show minorMinimum (Fin k) (U*(A*D*B)*V) d by rw [eq]; exact hd)
  exact le_antisymm (by simpa using fwd) (by simpa using rev)

theorem smithMinimum (k : ℕ) (hk : k ≤ m) (A B U V : Matrix (Fin m) (Fin m) ℚ_[p])
    (ua : U*A = 1) (bv : B*V = 1)
    (left : ∀ i j, ‖A i j‖ ≤ 1) (right : ∀ i j, ‖B i j‖ ≤ 1)
    (invLeft : ∀ i j, ‖U i j‖ ≤ 1) (invRight : ∀ i j, ‖V i j‖ ≤ 1)
    (e : Fin m → ℤ) (sorted : Monotone e) :
    minorMinimum (Fin k) (A * diagonal (fun i => (p : ℚ_[p]) ^ e i) * B)
      (∑ i, (e (firstIndices hk i) : ℚ)) := by
  let D := diagonal (fun i => (p : ℚ_[p]) ^ e i)
  have least (g : Fin k ↪ Fin m) :
      (∑ i, e (firstIndices hk i)) ≤ ∑ i, e (g i) := by
    have h := firstLeast (fun i => (e i : ℚ))
      (fun _ _ h => Int.cast_le.mpr (sorted h)) hk g
    exact_mod_cast h
  have best := diagonalMinimum (p := p) e (firstIndices hk) least
  let f := fun z : (Fin k → Fin m) × (Fin k → Fin m) => ((A*D*B).submatrix z.1 z.2).det
  classical
  let t := Finset.univ.filter fun z => f z ≠ 0
  have ht : t.Nonempty := by
    by_contra h
    have zero (u v : Fin k → Fin m) : f (u,v) = 0 := by
      by_contra ne
      exact h ⟨(u,v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
    have bound := transformedLower A B U V (fun i => (p : ℚ_[p]) ^ e i)
      (firstIndices hk) (firstIndices hk).injective ua bv 1 0 zero_le_one le_rfl
      invLeft invRight (fun u v _ _ => by change ‖f (u,v)‖ ≤ 0; rw [zero,norm_zero])
    simp only [mul_zero] at bound
    have pn : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    exact (norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr
      (fun i _ => zpow_ne_zero (e (firstIndices hk i)) pn))).not_ge bound
  obtain ⟨i,hi,hm⟩ := t.exists_min_image (fun z => ((f z).valuation : ℚ)) ht
  have min : minorMinimum (Fin k) (A*D*B) ((f i).valuation : ℚ) :=
    ⟨⟨i,(Finset.mem_filter.mp hi).2,rfl⟩,
      fun j hj => hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩
  have eq := integralMinimum k A D B U V ua bv left right invLeft invRight best min
  rw [eq]
  exact min

end Q473Plus.Exact
