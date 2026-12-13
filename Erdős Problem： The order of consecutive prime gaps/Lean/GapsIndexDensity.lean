import GapsDenMain
import GapsNth
import GapsNthBound
open Finset Filter
open scoped Classical
namespace Gaps.Density

def GoodIndex (R : ℝ) (π : Equiv.Perm (Fin 3)) (n : ℕ) : Prop :=
  let d := fun i : Fin 3 => Nat.nth Nat.Prime (n+i.val+1) - Nat.nth Nat.Prime (n+i.val)
  HasOrder d π ∧ Separated R d

theorem index_count {n N : ℕ} (below : 2 * N < Nat.nth Nat.Prime n)
    (R : ℝ) (π : Equiv.Perm (Fin 3)) (a b : ℝ) :
    ((Ioc N (2*N)).filter (Good R π a b)).card ≤ ((range n).filter (GoodIndex R π)).card := by
  have prime (p : ℕ) (hp : p ∈ (Ioc N (2*N)).filter (Good R π a b)) : Nat.Prime p := by
    obtain ⟨_,⟨P,hp,_,hP,_⟩,_⟩ := (mem_filter.mp hp).2
    exact hp ▸ hP 0
  apply card_le_card_of_injOn (Nat.count Nat.Prime)
  · intro p hp
    have eq := Nat.nth_count (prime p hp)
    obtain ⟨d,hreal,hord,hsep,_⟩ := (mem_filter.mp hp).2
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ((Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp ?_),?_⟩
    · rw [eq]
      exact lt_of_le_of_lt (mem_Ioc.mp (mem_filter.mp hp).1).2 below
    · have rn : Realizes (Nat.nth Nat.Prime (Nat.count Nat.Prime p)) d := eq.symm ▸ hreal
      rw [realizes_nth_iff.mp rn] at hord hsep
      exact ⟨hord,hsep⟩
  · intro p hp q hq eq
    exact (Nat.nth_count (prime p hp)).symm.trans
      ((congrArg (Nat.nth Nat.Prime) eq).trans (Nat.nth_count (prime q hq)))

theorem dyadic_index_density {R c α : ℝ} (hc : 0 < c)
    (many : ∀ᶠ N : ℕ in atTop, ∀ π : Equiv.Perm (Fin 3),
      c * N / Real.log N ≤ (((Ioc N (2*N)).filter (Good R π (c * Real.log N) (α * Real.log N))).card : ℝ))
    (π : Equiv.Perm (Fin 3)) :
    c / 8 ≤ liminf (fun n : ℕ => (((range n).filter (GoodIndex R π)).card : ℝ) / n) atTop := by
  refine le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop (x := (1 : ℝ)) ?_) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr
    rw [one_mul]
    exact_mod_cast (card_filter_le _ _).trans (card_range n).le
  obtain ⟨M,hM⟩ := eventually_atTop.mp many
  filter_upwards [nth_bound,eventually_gt_atTop (2*M)] with n bound hn
  have lo := Nat.add_two_le_nth_prime n
  have hprime : Nat.Prime (Nat.nth Nat.Prime n) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  obtain ⟨z,hz⟩ := hprime.odd_of_ne_two (by omega)
  let N := Nat.nth Nat.Prime n / 2
  have hi : 2 * N < Nat.nth Nat.Prime n := by unfold N; omega
  have large : M ≤ N := by unfold N; omega
  have hcnt := index_count hi R π (c * Real.log N) (α * Real.log N)
  have lb := (hM N large π).trans (Nat.cast_le.mpr hcnt)
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (le_div_iff₀ hpos).mpr
  apply le_trans _ lb
  change (n:ℝ) ≤ 8*(N:ℝ)/Real.log N at bound
  calc
    _ ≤ c/8 * (8*(N:ℝ)/Real.log N) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by ring

theorem positive_index_density {B : ℕ} (hB : 0 < B) (est : EventEstimates (100*B))
    {R : ℝ} (hR : 1 < R) (π : Equiv.Perm (Fin 3)) :
    0 < liminf (fun n : ℕ => (((range n).filter (GoodIndex R π)).card : ℝ) / n) atTop := by
  obtain ⟨c,hc,many⟩ := density hB est hR (show (0:ℝ) < 1 by norm_num)
  exact lt_of_lt_of_le (by positivity : 0 < c / 8) (dyadic_index_density hc many π)

#print axioms positive_index_density
end Gaps.Density
