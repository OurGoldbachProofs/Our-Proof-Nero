import Q484.Height.Grid

namespace Q484.Crystal

variable {E : Type*} [NormedAddCommGroup E] (Λ : AddSubgroup E)

/-- Flat distance on the quotient, expressed directly through lifts. -/
noncomputable def flatDist (x y : E ⧸ Λ) : ℝ :=
  sInf {r : ℝ | ∃ u : E, QuotientAddGroup.mk' Λ u = x - y ∧ ‖u‖ = r}

theorem flatDistLift {x y : E ⧸ Λ} {r : ℝ} (h : flatDist Λ x y < r) :
    ∃ u : E, QuotientAddGroup.mk' Λ u = x - y ∧ ‖u‖ < r := by
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (x - y)
  by_contra! hn
  apply (not_le_of_gt h)
  apply le_csInf
  · exact ⟨‖v‖, v, hv, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hn w hw

variable [space : NormedSpace ℝ E]

include space

/-- Line 1864. A positive lower bound for lengths in a fixed lattice
scales by 1/N on every translated N-division fibre. -/
theorem flatDistSeparated {c : ℝ} (gap : ∀ z ∈ Λ, z ≠ (0 : E) → c ≤ ‖z‖)
    {N : ℕ} (hN : 0 < N) {x y : E ⧸ Λ} (hne : x ≠ y)
    (he : N • x = N • y) : c / N ≤ flatDist Λ x y := by
  by_contra! h
  obtain ⟨u, hu, hr⟩ := flatDistLift Λ h
  have hm : QuotientAddGroup.mk' Λ (N • u) = QuotientAddGroup.mk' Λ 0 := by
    rw [map_nsmul, hu, smul_sub, he, sub_self, map_zero]
  have mem : N • u ∈ Λ := by
    simpa using QuotientAddGroup.eq_iff_sub_mem.mp hm
  have scale : ‖N • u‖ = (N : ℝ) * ‖u‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ N u, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hne' : N • u ≠ 0 := by
    intro hz
    have hu0 : u = 0 := by
      have hnorm := congrArg norm hz
      rw [scale, norm_zero] at hnorm
      exact norm_eq_zero.mp ((mul_eq_zero.mp hnorm).resolve_left (by positivity))
    rw [hu0, map_zero] at hu
    exact hne (sub_eq_zero.mp hu.symm)
  have lower := gap _ mem hne'
  rw [scale] at lower
  exact (not_lt_of_ge lower) (by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : (0 : ℝ) < N)).mp hr)

theorem archBlockUnique {c : ℝ} (hc : 0 < c)
    (gap : ∀ z ∈ Λ, z ≠ (0 : E) → c ≤ ‖z‖)
    {N L : ℕ} (hN : 0 < N) (hL : L ≤ N) (x t d : E ⧸ Λ)
    (ht : N • t = 0) (ho : ∀ a : ℕ, 0 < a → a < N → a • t ≠ 0)
    {i j : Fin L} (hi : flatDist Λ (x + i.val • t) d < c / (3 * N))
    (hj : flatDist Λ (x + j.val • t) d < c / (3 * N)) : i = j := by
  by_contra hij
  have inj := Q484.Height.grid_injective (N := L) x t
    (fun a ha hal => ho a ha (lt_of_lt_of_le hal hL))
  have he : N • (x + i.val • t) = N • (x + j.val • t) := by
    rw [smul_add, smul_add, smul_comm N i.val t, smul_comm N j.val t, ht,
      smul_zero, smul_zero]
  have lower := flatDistSeparated Λ gap hN (inj.ne hij) he
  obtain ⟨u, hu, ru⟩ := flatDistLift Λ hi
  obtain ⟨v, hv, rv⟩ := flatDistLift Λ hj
  have upper : flatDist Λ (x + i.val • t) (x + j.val • t) ≤ ‖u - v‖ := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨w, _, rfl⟩
      exact norm_nonneg w
    · exact ⟨u - v, by rw [map_sub, hu, hv, sub_sub_sub_cancel_right], rfl⟩
  have small : c / (3 * N) + c / (3 * N) < c / N := by
    have hn : (0 : ℝ) < N := by positivity
    field_simp
    linarith
  exact (not_lt_of_ge (lower.trans (upper.trans (norm_sub_le u v))))
    ((add_lt_add ru rv).trans small)

end Q484.Crystal
