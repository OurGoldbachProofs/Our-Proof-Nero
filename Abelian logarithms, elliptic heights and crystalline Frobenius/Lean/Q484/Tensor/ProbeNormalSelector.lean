import Q484.Tensor.ProbeRescale
import Q484.Spectral.FullDiagonal
import Q484.Spectral.IncidentProduct

namespace Q484.Tensor
open Q484.Spectral Real
open scoped Classical

variable {S : Type} [Fintype S]

theorem probe_univ_diagonal_value (Q : OrdinarySystem S) (D : Type) [Fintype D]
    [Nonempty S] :
    Q.value (fun i => i ∈ (Set.univ : Set S) → D) (fullDiagonal Set.univ D) =
      Fintype.card D := by
  let e : ∀ i : S, (i ∈ (Set.univ : Set S) → D) ≃ (D × Unit) := fun i =>
    { toFun := fun f => (f (Set.mem_univ i), ())
      invFun := fun y _ => y.1
      left_inv := fun f => by funext h; rfl
      right_inv := fun y => by cases y; rfl }
  let V : D → (S → Unit) → ℂ := fun _ _ => 1
  have he : fullDiagonal (Set.univ : Set S) D =
      (fun x => blockTensor (d := fun _ : S => Unit) V (fun i => e i (x i))) := by
    funext x
    rw [fullDiagonal, blockTensor]
    split
    · rename_i h
      obtain ⟨a,ha⟩ := h
      rw [Finset.sum_eq_single a]
      · simp [e, V, ha]
      · intro b _ hb
        rw [if_neg]
        intro heq
        obtain ⟨i⟩ := ‹Nonempty S›
        exact hb ((heq i).symm.trans (ha i (Set.mem_univ i)))
      · simp
    · rename_i h
      symm
      apply Finset.sum_eq_zero
      intro a _
      exact if_neg (fun heq => h ⟨a,fun i _ => heq i⟩)
  rw [he, Q.relabel (D := fun i => i ∈ (Set.univ : Set S) → D)
    (E := fun _ => D × Unit) e _, Q.add]
  have hv (i : D) : Q.value (fun _ => Unit) (V i) = 1 := Q.unit 1 one_ne_zero
  simp [hv]

theorem ProbeNormal.selector [Nonempty S] {cost : ProbeGlobalCost} {x : S → ℝ × ℝ}
    {Q : OrdinarySystem S} {t : ℝ} (normal : ProbeNormal cost x Q t)
    {vJ : ℝ} (h : cost S x (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) = vJ) : t = vJ := by
  rw [normal.value _ _ (fullDiagonal_ne_zero _ _), probe_univ_diagonal_value,
    ZMod.card, Nat.cast_ofNat, div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',
    mul_one] at h
  exact h

end Q484.Tensor
