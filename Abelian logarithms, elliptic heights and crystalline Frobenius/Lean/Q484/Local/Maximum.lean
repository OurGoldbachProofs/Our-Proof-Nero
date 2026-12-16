import Mathlib

namespace Q484.Local

variable {K R C : Type*} [NormedField K]
  (I : Type*) [Fintype I] [DecidableEq I]

/-- Repeating a column is allowed in the finite search. In particular every
single-column replacement used in Cramer's rule belongs to the search. -/
theorem maximum_minor_replacement (A : Matrix R C K) (r : I → R) (c : I → C)
    (h : ∀ c' : I → C, ‖(A.submatrix r c').det‖ ≤ ‖(A.submatrix r c).det‖)
    (i : I) (j : C) :
    ‖((A.submatrix r c).updateCol i (fun a => A (r a) j)).det‖ ≤
      ‖(A.submatrix r c).det‖ := by
  have he : (A.submatrix r c).updateCol i (fun a => A (r a) j) =
      A.submatrix r (Function.update c i j) := by
    ext a b
    by_cases hb : b = i
    · subst b
      simp [Matrix.updateCol]
    · simp [Matrix.updateCol, hb, Ne.symm hb]
  rw [he]
  exact h _

variable [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]

theorem exists_maximum_minor (A : Matrix R C K) :
    ∃ (r : I → R) (c : I → C),
      (∀ (r' : I → R) (c' : I → C), ‖(A.submatrix r' c').det‖ ≤ ‖(A.submatrix r c).det‖) ∧
      (∀ (i : I) (j : C), ‖((A.submatrix r c).updateCol i (fun a => A (r a) j)).det‖ ≤
        ‖(A.submatrix r c).det‖) := by
  classical
  obtain ⟨⟨r, c⟩, _, h⟩ := Finset.exists_max_image Finset.univ
    (fun p : (I → R) × (I → C) => ‖(A.submatrix p.1 p.2).det‖) Finset.univ_nonempty
  have hm (r' : I → R) (c' : I → C) :
      ‖(A.submatrix r' c').det‖ ≤ ‖(A.submatrix r c).det‖ :=
    h (r', c') (Finset.mem_univ _)
  exact ⟨r, c, hm, maximum_minor_replacement I A r c (hm r)⟩

theorem exists_nonsingular_maximum_minor (A : Matrix R C K)
    (r₀ : I → R) (c₀ : I → C) (h₀ : (A.submatrix r₀ c₀).det ≠ 0) :
    ∃ (r : I → R) (c : I → C), (A.submatrix r c).det ≠ 0 ∧
      (∀ (r' : I → R) (c' : I → C), ‖(A.submatrix r' c').det‖ ≤ ‖(A.submatrix r c).det‖) ∧
      (∀ (i : I) (j : C), ‖((A.submatrix r c).updateCol i (fun a => A (r a) j)).det‖ ≤
        ‖(A.submatrix r c).det‖) := by
  obtain ⟨r, c, hm, hr⟩ := exists_maximum_minor I A
  exact ⟨r, c, norm_pos_iff.mp ((norm_pos_iff.mpr h₀).trans_le (hm r₀ c₀)), hm, hr⟩

end Q484.Local
