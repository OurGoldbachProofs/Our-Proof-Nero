import Mathlib

open Finset
namespace Gaps.Fac

-- Sum over all starts first, charging each left endpoint at most once per offset.
theorem run_small {K k : ℕ} (selected : Finset (Fin K)) (cost : Fin K → Fin K → ℕ)
    (hk : 0 < k)
    (bound : (∑ i ∈ selected, ∑ j ∈ selected, if i < j then cost i j else 0) + 1024*k ≤ 512*selected.card) :
    ∃ f : Fin (k+1) → Fin K, StrictMono f ∧ (∀ i, f i ∈ selected) ∧
      (∀ i : Fin k, ∀ j ∈ selected, f i.castSucc < j → j < f i.succ → False) ∧
      (∑ i : Fin k, cost (f i.castSucc) (f i.succ)) ≤ 512*k := by
  let index (a : Fin (selected.card-k)) (i : Fin (k+1)) : Fin selected.card :=
    ⟨a.val + i.val, by omega⟩
  let f (a : Fin (selected.card-k)) (i : Fin (k+1)) := selected.orderEmbOfFin rfl (index a i)
  have mono (a) : StrictMono (f a) := by
    intro i j h
    apply (selected.orderEmbOfFin rfl).strictMono
    exact Nat.add_lt_add_left h _
  have mem (a i) : f a i ∈ selected := selected.orderEmbOfFin_mem _ _
  have upper (i : Fin k) :
      (∑ a, cost (f a i.castSucc) (f a i.succ)) ≤
        ∑ x ∈ selected, ∑ y ∈ selected, if x < y then cost x y else 0 := by
    refine sum_le_sum_of_injOn (fun a => f a i.castSucc) ?_ ?_ ?_ (fun _ _ _ => Nat.zero_le _)
    · intro a _ b _ eq
      have e := (selected.orderEmbOfFin rfl).injective eq
      exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))
    · intro y hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      exact mem _ _
    · intro a _
      have lt : f a i.castSucc < f a i.succ := mono a Fin.castSucc_lt_succ
      simpa only [if_pos lt] using
        (single_le_sum (f := fun y => if f a i.castSucc < y then cost (f a i.castSucc) y else 0)
          (fun _ _ => Nat.zero_le _) (mem a i.succ))
  by_contra! fail
  have lower : (selected.card-k)*(512*k) ≤
      ∑ a, ∑ i : Fin k, cost (f a i.castSucc) (f a i.succ) := by
    calc
      _ = ∑ _a : Fin (selected.card-k), 512*k := by simp
      _ ≤ _ := by
        refine sum_le_sum fun a _ => le_of_lt (fail (f a) (mono a) (mem a) ?_)
        intro i j hj l r
        obtain ⟨b,rfl⟩ := (show j ∈ Set.range (selected.orderEmbOfFin rfl) by simpa using hj)
        have l' := (selected.orderEmbOfFin rfl).lt_iff_lt.mp l
        have r' := (selected.orderEmbOfFin rfl).lt_iff_lt.mp r
        simp only [index, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at l' r'
        omega
  rw [sum_comm] at lower
  have h := lower.trans (sum_le_sum fun i _ => upper i)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  have hx : selected.card - k + k = selected.card := by omega
  nlinarith [Nat.mul_le_mul_left k bound, congrArg (fun n => n*k) hx]

#print axioms run_small
end Gaps.Fac
