import GapsFixedPattern
open Finset
namespace Gaps.Density
open Gaps.Fixed
theorem forced_pattern (π : Equiv.Perm (Fin 3))
    (h : ∀ S : Finset (Equiv.Perm (Fin 3)), (∀ rev dec : Bool, ∀ p : Fin 3, 0 < p.val →
      ∃ σ ∈ S, Pattern rev dec p σ) → 4*3-6 ≤ S.card) :
    ∃ rev dec : Bool, ∃ p : Fin 3, 0 < p.val ∧
      ∀ σ, Pattern rev dec p σ → σ = π := by
  classical
  by_contra! hn
  have bad := h (univ.erase π) (by
    intro rev dec p hp
    obtain ⟨σ,hs,ne⟩ := hn rev dec p hp
    exact ⟨σ,mem_erase.mpr ⟨ne,mem_univ _⟩,hs⟩)
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_perm,Fintype.card_fin] at bad
  norm_num [Nat.factorial] at bad

theorem sum_three {K : ℕ} (H : Fin K → ℕ) (hH : StrictMono H)
    (I : Fin 4 → Fin K) (hi : StrictMono I)
    (y : ℕ) (bound : ∀ i, (H i : ℝ) < y) :
    (∑ j : Fin 3, ((H (I j.succ) - H (I j.castSucc) : ℕ) : ℝ)) < y := by
  have step : ∀ j : Fin 3, H (I j.castSucc) ≤ H (I j.succ) :=
    fun j => (hH (hi Fin.castSucc_lt_succ)).le
  simp only [Nat.cast_sub (step _),Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change (H (I 1) : ℝ) - H (I 0) + (H (I 2) - (H (I 1) : ℝ) + (H (I 3) - (H (I 2) : ℝ))) < y
  linarith [bound (I 3), Nat.cast_nonneg (α := ℝ) (H (I 0))]
#print axioms forced_pattern
#print axioms sum_three
end Gaps.Density
