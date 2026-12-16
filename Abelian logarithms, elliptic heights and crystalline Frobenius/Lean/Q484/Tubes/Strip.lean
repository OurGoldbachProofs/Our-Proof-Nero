import Q484.Arch.Axis

namespace Q484.Tubes
open Q484.Arch

theorem archGrid_strip_fraction {G : Type*} {d N : ℕ}
    (hN : 0 < N) (e : G ≃ (Fin d → Fin N)) (δ : ℝ) (hδ : 0 ≤ δ)
    (s : Finset G)
    (hs : ∀ i ∈ s, ∃ k, (e i k).val / (N : ℝ) ≤ δ ∨
      1 - δ ≤ (e i k).val / (N : ℝ)) :
    (s.card : ℝ) / (N : ℝ) ^ d ≤ 2 * d * (δ + 1 / (N : ℝ)) := by
  classical
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  let L := ⌊δ * N⌋₊ + 1
  have hL : δ * N < (L : ℝ) := by
    simpa [L] using Nat.lt_floor_add_one (δ * N)
  let t := axisEdges N N L
  have ht : t.card ≤ 2 * L := by
    simpa [t, Nat.div_self hN] using axisEdges_card hN (le_refl N) L
  have hit (x : ↥s) : ∃ k, e x.val k ∈ t := by
    obtain ⟨k, hk⟩ := hs x.val x.property
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rcases hk with h | h
    · have hl : (e x.val k).val < L := by
        exact_mod_cast ((div_le_iff₀ hp).mp h).trans_lt hL
      exact Or.inl (by omega)
    · have hu : N ≤ (e x.val k).val + L := by
        have hh := (le_div_iff₀ hp).mp h
        exact_mod_cast (show (N : ℝ) ≤ ((e x.val k).val : ℝ) + L by linarith)
      exact Or.inr ((axisInterval hN (le_refl N) _
        (axisIndex_lt hN (le_refl N) (e x.val k))).2.1.trans hu)
  choose k hk using hit
  let swap : (↥s × Fin N) → (Fin d × ↥t × (Fin d → Fin N)) :=
    fun p => (k p.1, ⟨_, hk p.1⟩, Function.update (e p.1.val) (k p.1) p.2)
  let restore : (Fin d × ↥t × (Fin d → Fin N)) → (G × Fin N) :=
    fun p => (e.symm (Function.update p.2.2 p.1 p.2.1.val), p.2.2 p.1)
  have undo (p : ↥s × Fin N) : restore (swap p) = (p.1.val, p.2) := by
    simp [restore, swap]
  have inj : Function.Injective swap := by
    intro p q h
    have he := congrArg restore h
    rw [undo, undo] at he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun a : G × Fin N => a.2) he)
  have hc : s.card * N ≤ d * (t.card * N ^ d) := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective swap inj
  have hm : (s.card : ℝ) * N ≤ (d : ℝ) * (2 * (L : ℝ) * (N : ℝ) ^ d) := by
    exact_mod_cast hc.trans (Nat.mul_le_mul_left d (Nat.mul_le_mul_right _ ht))
  have hb : (L : ℝ) ≤ δ * N + 1 := by
    unfold L
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (mul_nonneg hδ hp.le)) le_rfl
  apply (div_le_iff₀ (pow_pos hp d)).mpr
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ _ := hm
    _ ≤ (d : ℝ) * (2 * (δ * N + 1) * (N : ℝ) ^ d) := by gcongr
    _ = _ := by field_simp <;> ring

end Q484.Tubes


