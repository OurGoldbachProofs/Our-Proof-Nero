import SymBase
open scoped Classical
namespace SymPrime

theorem grid_cover (a b t : ℝ) (ht : 0 < t) (h : t ≤ b-a) :
    ∃ S : Finset ℝ, (S.card:ℝ)*t ≤ 2*(b-a) ∧ ∀ x ∈ Set.Ioo a b, ∃ y ∈ S, |x-y|<t := by
  let f := fun i : ℕ => a + (i:ℝ)*t
  refine ⟨(Finset.range (⌊(b-a)/t⌋₊ + 1)).image f, ?_, ?_⟩
  · have card := Finset.card_image_le (s := Finset.range (⌊(b-a)/t⌋₊ + 1)) (f := f)
    rw [Finset.card_range] at card
    have bound := (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg (by linarith : 0 ≤ b-a) ht.le))
    have step := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr card) ht.le
    push_cast at step
    linarith
  · intro x hx
    obtain ⟨ha,hb⟩ := hx
    have step := Nat.floor_mono (div_le_div_of_nonneg_right (show x-a ≤ b-a by linarith) ht.le)
    refine ⟨_, Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le step), rfl⟩, ?_⟩
    have bound := (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ha.le) ht.le))
    have lo := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one ((x-a)/t))
    unfold f
    rw [abs_of_nonneg (by linarith)]
    linarith
#print axioms grid_cover
end SymPrime
