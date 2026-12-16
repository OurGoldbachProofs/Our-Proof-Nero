import Q484.Height.MarkedRestrict

namespace Q484.Height

variable {E A : Type*} [AddCommGroup E] [AddCommGroup A]
  (N : ℕ) (j : E →+ A) (P : E)

/-- A field carrying one division point and all the torsion carries all
the marked classes. No additional field of definition for the integers
in the representatives is needed. -/
theorem markedBaseChange_surjective (hj : Function.Injective j)
    (Q : E) (hQ : N • Q = P)
    (torsion : ∀ y : A, N • y = 0 → ∃ z, j z = y) :
    Function.Surjective (markedBaseChange N j P) := by
  intro b
  refine Quotient.inductionOn b ?_
  rintro ⟨x,y⟩
  obtain ⟨z,hz⟩ := torsion (y.val - x • j Q) (by
    rw [smul_sub,y.property,smul_comm N x,← map_nsmul,hQ,sub_self])
  have ht : j (z + x • Q) = y.val := by
    rw [map_add,hz,map_zsmul,sub_add_cancel]
  have hs : N • (z + x • Q) = x • P := by
    apply hj
    rw [map_nsmul,ht,y.property,map_zsmul]
  refine ⟨Quotient.mk _ ⟨x,⟨z + x • Q,hs⟩⟩,?_⟩
  apply Quotient.sound
  refine ⟨0,?_,?_⟩
  · change x = x + (0 : ℤ) * N
    simp
  · change y.val = j (z + x • Q) + (0 : ℤ) • j P
    rw [ht,zero_smul,add_zero]

noncomputable def markedSplittingEquiv (hj : Function.Injective j)
    (Q : E) (hQ : N • Q = P)
    (torsion : ∀ y : A, N • y = 0 → ∃ z, j z = y) :
    MarkedDivision N P ≃ MarkedDivision N (j P) :=
  Equiv.ofBijective (markedBaseChange N j P)
    ⟨markedBaseChange_injective N j P hj,markedBaseChange_surjective N j P hj Q hQ torsion⟩

end Q484.Height
