import Mathlib

namespace Q473Plus.Volume

variable {G : Type} [CommGroup G]

theorem free_cuts (G : Type) [CommGroup G] [Group.FG G] :
    ∃ (J : Type) (_ : Fintype J) (c : J → G →* Multiplicative ℤ),
      ∀ g, IsOfFinOrder g ↔ ∀ j, (c j g).toAdd = 0 := by
  obtain ⟨ι, J, fi, fj, p, hp, e, ⟨f⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  let _ : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let c : J → G →* Multiplicative ℤ := fun j =>
    { toFun := fun g => (f g).1 j
      map_one' := by simp
      map_mul' := by intros; simp }
  refine ⟨J, fj, c, fun g => ⟨?_, ?_⟩⟩
  · intro hg j
    obtain ⟨k, hk, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
    have hz : (k : ℤ) * (c j g).toAdd = 0 := by
      have h := congrArg Multiplicative.toAdd (congrArg (c j) he)
      rw [map_pow, map_one] at h
      change k • (c j g).toAdd = (0 : ℤ) at h
      rw [nsmul_eq_mul] at h
      exact h
    exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hk.ne')
  · intro h
    have first : (f g).1 = 1 := by
      funext j
      exact Multiplicative.toAdd.injective (h j)
    obtain ⟨k, hk, he⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (isOfFinOrder_of_finite (f g).2)
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, f.injective ?_⟩
    rw [map_pow, map_one]
    apply Prod.ext
    · change (f g).1 ^ k = 1
      rw [first, one_pow]
    · exact he

theorem finite_ray_iff_free_cuts {I J : Type} [Fintype I]
    (c : J → G →* Multiplicative ℤ)
    (detect : ∀ g, IsOfFinOrder g ↔ ∀ j, (c j g).toAdd = 0)
    (T : I → G) (w : I → ℕ) :
    IsOfFinOrder (∏ i, T i ^ w i) ↔
      ∀ j, (∑ i, (w i : ℤ) * (c j (T i)).toAdd) = 0 := by
  rw [detect]
  have h (j : J) (s : Finset I) :
      (c j (∏ i ∈ s, T i ^ w i)).toAdd =
        ∑ i ∈ s, (w i : ℤ) * (c j (T i)).toAdd := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, map_mul, map_pow, ← ih,
        ← nsmul_eq_mul]
      rfl
  simp only [h]

end Q473Plus.Volume
