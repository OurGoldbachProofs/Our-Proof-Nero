import Q484.Smooth.GlobalRelabel

namespace Q484.Smooth
open Q484.Compression Matrix
noncomputable section

private theorem residue_separate {N : ℕ} {ι : Type} [DecidableEq ι] (S : Finset (Finset ι))
    (f : ↥S → ZMod N)
    (h : ∀ r : ι → ZMod N, (∑ b : ↥S, (∏ i ∈ b.val, r i) * f b) = 0)
    (a : ↥S) : f a = 0 := by
  classical
  suffices ∀ n : ℕ, ∀ c : ↥S, c.val.card = n → f c = 0 from this _ a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c hc
    have hs := h (fun i => if i ∈ c.val then 1 else 0)
    rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c)] at hs
    · have ho : (∏ i ∈ c.val, if i ∈ c.val then (1 : ZMod N) else 0) = 1 :=
        Finset.prod_eq_one fun i hi => if_pos hi
      rwa [ho, one_mul] at hs
    · intro b _ hbc
      by_cases hb : b.val ⊆ c.val
      · have hlt : b.val.card < c.val.card :=
          Finset.card_lt_card ⟨hb, fun hr => hbc (Subtype.ext (Finset.Subset.antisymm hb hr))⟩
        rw [ih _ (hlt.trans_eq hc) b rfl, mul_zero]
      · obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp hb
        have hz : (∏ j ∈ b.val, if j ∈ c.val then (1 : ZMod N) else 0) = 0 :=
          Finset.prod_eq_zero hi (if_neg hn)
        rw [hz, zero_mul]

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {d N : ℕ} [NeZero N]

theorem globalResidue_injective :
    Function.Injective (globalResidue (α := α) (β := β) (d := d) (N := N)) := by
  intro l l' h
  funext a
  apply sub_eq_zero.mp
  refine residue_separate (allSelections α (β × Fin d)) (fun c => l c - l' c) ?_ a
  intro r
  simp only [mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun h (fun t j => r (t.1,t.2,j)))

variable (κ : (ZMod N)ˣ) (g D : Matrix (Fin d) (Fin d) (ZMod N)) (hD : D * g = 1)

include hD in
theorem globalRelabel_injective :
    Function.Injective (globalRelabel (α := α) (β := β) κ g) := by
  intro l l' h
  apply globalResidue_injective
  funext y
  let y' := fun t => ((κ : ZMod N) • y t) ᵥ* D
  have hy : ∀ t j, ∑ i, y' t i * g i j = (κ : ZMod N) * y t j := by
    intro t j
    change (y' t ᵥ* g) j = _
    unfold y'
    rw [vecMul_vecMul, hD, vecMul_one]
    rfl
  have he := globalResidue_relabel κ g l y y' hy
  rw [h, globalResidue_relabel κ g l' y y' hy] at he
  have hh := congrArg (fun z : ZMod N => (↑κ⁻¹ : ZMod N) * z) he
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using hh.symm

include hD in
theorem globalRelabel_bijective :
    Function.Bijective (globalRelabel (α := α) (β := β) κ g) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨globalRelabel_injective κ g D hD, rfl⟩

end
end Q484.Smooth

