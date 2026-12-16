import Q473Plus.Effect.Covolume

namespace Q473Plus.Effect.Coleman

open Q473.Polar Module

variable {E : Type*} [AddCommGroup E] {n : ℕ}

theorem subgroup_basis (b : Basis (Fin n) ℤ E) (A : AddSubgroup E)
    (h : A.index ≠ 0) : Nonempty (Basis (Fin n) ℤ A) := by
  letI : Module.Free ℤ E := Module.Free.of_basis b
  letI : Module.Finite ℤ E := Module.Finite.of_basis b
  letI : A.FiniteIndex := ⟨h⟩
  obtain ⟨m,v⟩ := A.toIntSubmodule.basisOfPid b
  have vm : Basis (Fin m) ℤ A := v
  have hm : m = n := by
    have he := AddSubgroup.finrank_eq_of_finiteIndex A
    rw [finrank_eq_card_basis vm, finrank_eq_card_basis b, Fintype.card_fin,
      Fintype.card_fin] at he
    exact he
  subst m
  exact ⟨vm⟩

noncomputable def columns (b : Basis (Fin n) ℤ E) {A : AddSubgroup E}
    (v : Basis (Fin n) ℤ A) : Matrix (Fin n) (Fin n) ℝ :=
  (Int.castRingHom ℝ).mapMatrix (b.toMatrix (fun i => (v i : E)))

theorem index_columns (b : Basis (Fin n) ℤ E) {A : AddSubgroup E}
    (v : Basis (Fin n) ℤ A) :
    (A.index : ℝ) = |(columns b v).det| := by
  rw [AddSubgroup.index_eq_natAbs_det b A v, Basis.det_apply, columns,
    ← RingHom.map_det, Nat.cast_natAbs, Int.cast_abs]
  rfl

noncomputable def pairing (b : Basis (Fin n) ℤ E) (G : Matrix (Fin n) (Fin n) ℝ)
    (x y : E) : ℝ :=
  ∑ j, (∑ i, (b.repr x i : ℝ) * G i j) * (b.repr y j : ℝ)

theorem gram_entry (b : Basis (Fin n) ℤ E) {A : AddSubgroup E}
    (v : Basis (Fin n) ℤ A) (G : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ((columns b v).transpose * G * columns b v) i j =
      pairing b G (v i) (v j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, columns, pairing]
  rfl

theorem gram_of_equiv (b c : Basis (Fin n) ℤ E) (A B : AddSubgroup E)
    (h : A.index ≠ 0) (f : A ≃+ B) (p q : ℕ)
    (G : Matrix (Fin n) (Fin n) ℝ)
    (iso : ∀ x y : A, (q : ℝ)^2 * pairing b G x y =
      (p : ℝ)^2 * pairing c G (f x) (f y)) :
    ∃ X Y : Matrix (Fin n) (Fin n) ℝ, (A.index : ℝ) = |X.det| ∧
      (B.index : ℝ) = |Y.det| ∧ (q : ℝ)^2 • (X.transpose * G * X) =
        (p : ℝ)^2 • (Y.transpose * G * Y) := by
  obtain ⟨v⟩ := subgroup_basis b A h
  let w := v.map f.toIntLinearEquiv
  refine ⟨columns b v, columns c w, index_columns b v, index_columns c w, ?_⟩
  ext i j
  rw [Matrix.smul_apply, Matrix.smul_apply, gram_entry, gram_entry]
  exact iso (v i) (v j)

end Q473Plus.Effect.Coleman
