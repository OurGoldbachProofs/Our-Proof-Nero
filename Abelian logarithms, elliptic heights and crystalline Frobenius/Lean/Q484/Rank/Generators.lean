import Mathlib

namespace Q484.Rank

variable {G M : Type*} [AddCommGroup G] [AddCommGroup M] [Module ℚ M]

private theorem clear_rational_span (f : G →+ M) {n : ℕ} (v : Fin n → G)
    (x : M) (hx : x ∈ Submodule.span ℚ (Set.range (fun i => f (v i)))) :
    ∃ a : ℤ, a ≠ 0 ∧ ∃ y ∈ Submodule.span ℤ (Set.range v), f y = a • x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, one_ne_zero, v i, Submodule.subset_span (Set.mem_range_self i), by simp⟩
  | zero => exact ⟨1, one_ne_zero, 0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨a, ha, u, hu, he⟩ := ihx
    obtain ⟨b, hb, w, hw, hf⟩ := ihy
    refine ⟨a*b, mul_ne_zero ha hb, b • u + a • w,
      Submodule.add_mem _ (Submodule.smul_mem _ b hu) (Submodule.smul_mem _ a hw), ?_⟩
    rw [map_add, map_zsmul, map_zsmul, he, hf, smul_add, smul_smul, smul_smul, mul_comm b a]
  | smul q x _ ih =>
    obtain ⟨a, ha, u, hu, he⟩ := ih
    refine ⟨(q.den : ℤ)*a, mul_ne_zero (by exact_mod_cast q.den_ne_zero) ha,
      q.num • u, Submodule.smul_mem _ _ hu, ?_⟩
    rw [map_zsmul, he, smul_smul, ← Int.cast_smul_eq_zsmul ℚ,
      ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
    push_cast
    rw [mul_right_comm, Rat.den_mul_eq_num]

theorem exists_rational_generators [FiniteDimensional ℚ M] (Γ : AddSubgroup G)
    (r : G →+ M) (hker : ∀ x : G, r x = 0 → ∃ a : ℤ, a ≠ 0 ∧ a • x = 0) :
    ∃ n : ℕ, ∃ v : Fin n → Γ, LinearIndependent ℚ (fun i => r (v i : G)) ∧
      ∀ x : Γ, ∃ a : ℤ, a ≠ 0 ∧ a • x ∈ Submodule.span ℤ (Set.range v) := by
  classical
  let f := r.comp Γ.subtype
  let sizes : Set ℕ := {n | ∃ v : Fin n → Γ, LinearIndependent ℚ (fun i => f (v i))}
  have hne : sizes.Nonempty := ⟨0, Fin.elim0, linearIndependent_empty_type⟩
  have hb : BddAbove sizes := by
    refine ⟨Module.finrank ℚ M, ?_⟩
    rintro n ⟨v, hv⟩
    simpa using hv.fintype_card_le_finrank
  obtain ⟨v, hv⟩ := (show ∃ v : Fin (sSup sizes) → Γ,
      LinearIndependent ℚ (fun i => f (v i)) from Nat.sSup_mem hne hb)
  refine ⟨sSup sizes, v, hv, ?_⟩
  intro x
  have hx : f x ∈ Submodule.span ℚ (Set.range (fun i => f (v i))) := by
    by_contra h
    have hi : LinearIndependent ℚ
        (fun i : Option (Fin (sSup sizes)) => i.elim (f x) (fun j => f (v j))) :=
      linearIndependent_option.mpr ⟨hv, h⟩
    have hmore : sSup sizes + 1 ∈ sizes := by
      let e := finSuccEquiv (sSup sizes)
      refine ⟨fun i => (e i).elim x v, ?_⟩
      have he : (fun i => f ((e i).elim x v)) =
          (fun i : Option (Fin (sSup sizes)) => i.elim (f x) (fun j => f (v j))) ∘ e := by
        funext i
        simp only [Function.comp_apply]
        cases e i <;> rfl
      rw [he]
      exact hi.comp e e.injective
    exact Nat.not_succ_le_self _ (le_csSup hb hmore)
  obtain ⟨a, ha, y, hy, he⟩ := clear_rational_span f v (f x) hx
  have hz : f (a • x - y) = 0 := by rw [map_sub, map_zsmul, he, sub_self]
  obtain ⟨b, hb', hzero⟩ := hker ((a • x - y : Γ) : G) hz
  have heq : b • (a • x - y) = (0 : Γ) := by
    apply Subtype.ext
    exact hzero
  rw [smul_sub, smul_smul, sub_eq_zero] at heq
  refine ⟨b*a, mul_ne_zero hb' ha, ?_⟩
  rw [heq]
  exact Submodule.smul_mem _ b hy

end Q484.Rank
