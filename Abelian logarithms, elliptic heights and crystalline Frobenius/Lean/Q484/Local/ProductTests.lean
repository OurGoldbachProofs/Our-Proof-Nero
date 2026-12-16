import Q484.Local.SelectedProduct
import Q484.Tubes.Count

namespace Q484.Local
open Finset

variable {A J T H : Type*} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H]

theorem product_fiber_count (j : J) (s : Finset A) :
    (univ.filter (fun x : J → A => x j ∈ s)).card ≤
      s.card * Fintype.card A ^ (Fintype.card J - 1) := by
  let split : ↥(univ.filter (fun x : J → A => x j ∈ s)) →
      ↥s × (↥(({j} : Finset J)ᶜ) → A) :=
    fun x => (⟨x.val j, (mem_filter.mp x.property).2⟩, fun k => x.val k.val)
  have hi : Function.Injective split := by
    intro x y he
    apply Subtype.ext
    funext k
    by_cases hk : k = j
    · subst k
      exact congrArg Subtype.val (congrArg Prod.fst he)
    · exact congrFun (congrArg Prod.snd he) ⟨k, by simp [hk]⟩
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, card_compl,
    card_singleton] using Fintype.card_le_of_injective split hi

/-- H indexes coefficients. An arbitrary test may use any subcollection
of the projected bad sets. The output supplies both hb and hbq of selectedProduct. -/
theorem product_tests_count (tests : Finset T) (bad : T → Finset (J → A))
    (s : T → J → H → Finset A) (b q : ℕ)
    (cover : ∀ t ∈ tests, ∀ x ∈ bad t, ∃ j h, x j ∈ s t j h)
    (count : ∀ t ∈ tests, ∀ j h, (s t j h).card ≤ b)
    (scale : Fintype.card J * Fintype.card H * b * q ≤ Fintype.card A) :
    ∃ B : ℕ, (∀ t ∈ tests, (bad t).card ≤ B) ∧ B * q ≤ Fintype.card (J → A) := by
  refine ⟨Fintype.card J * Fintype.card H * b * Fintype.card A ^ (Fintype.card J - 1), ?_, ?_⟩
  · intro t ht
    let S := fun p : J × H => univ.filter (fun x : J → A => x p.1 ∈ s t p.1 p.2)
    have hs : bad t ⊆ univ.biUnion S := by
      intro x hx
      obtain ⟨j, h, he⟩ := cover t ht x hx
      exact mem_biUnion.mpr ⟨(j,h), mem_univ _, mem_filter.mpr ⟨mem_univ _, he⟩⟩
    have each (p : J × H) (_ : p ∈ (univ : Finset (J × H))) :
        (S p).card ≤ b * Fintype.card A ^ (Fintype.card J - 1) :=
      (product_fiber_count p.1 _).trans (Nat.mul_le_mul_right _ (count t ht _ _))
    refine (card_le_card hs).trans (card_biUnion_le.trans ((sum_le_sum each).trans ?_))
    simp [Fintype.card_prod, Nat.mul_assoc]
  · rw [Nat.mul_right_comm, Fintype.card_fun]
    by_cases hj : Fintype.card J = 0
    · simp [hj]
    refine (Nat.mul_le_mul_right _ scale).trans ?_
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]

/-- Convert the floor bound from Tubes.Count.local_grid_count into a
relative count using the grid cardinality, with a union over factors and coefficients. -/
theorem product_tube_scale {N d q m : ℕ} {K R α : ℝ}
    (hK : 0 ≤ K) (hR : 0 < R)
    (h : (m : ℝ) * K * q ≤ R ^ α) :
    m * ⌊K * (R ^ α)⁻¹ * (N : ℝ)^d⌋₊ * q ≤ N^d := by
  have hh := Nat.floor_le (by positivity : 0 ≤ K * (R ^ α)⁻¹ * (N : ℝ)^d)
  have hk := (div_le_iff₀ (by positivity : 0 < R ^ α)).mpr
    (by simpa using h : (m : ℝ) * K * q ≤ 1 * R ^ α)
  have hreal : (m : ℝ) * ⌊K * (R ^ α)⁻¹ * (N : ℝ)^d⌋₊ * q ≤ (N : ℝ)^d := by
    calc
      _ ≤ (m : ℝ) * (K * (R ^ α)⁻¹ * (N : ℝ)^d) * q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)
      _ = ((m : ℝ) * K * q / R ^ α) * (N : ℝ)^d := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (N : ℝ)^d)).trans
        (one_mul _).le
  exact_mod_cast hreal

end Q484.Local
