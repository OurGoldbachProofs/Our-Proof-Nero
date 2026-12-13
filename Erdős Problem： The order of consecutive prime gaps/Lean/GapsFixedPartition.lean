import GapsFixedMirror
namespace Gaps.Fixed
open Finset
variable {K B : ℕ}

def blocks (B : ℕ) (rev : Bool) (j : Fin 100) : Finset (Fin K) :=
  univ.filter (fun i => (orient rev i).val / B = j.val)

private theorem turn (rev : Bool) : Function.Involutive (orient (n := K) rev) := by
  intro i
  cases rev <;> simp [orient]

private theorem block_mem {rev : Bool} {i : Fin 100} {x : Fin K} :
    x ∈ blocks B rev i ↔ (orient rev x).val / B = i.val := by simp [blocks]

theorem blocks_size (hK : K = 100 * B) (hB : 0 < B) (rev : Bool) (i : Fin 100) :
    (blocks (K := K) B rev i).card * 100 = K := by
  have iffdiv (n : ℕ) : n / B = i.val ↔ n ∈ Ico (i.val * B) ((i.val+1)*B) := by
    rw [mem_Ico, ← Nat.le_div_iff_mul_le hB, ← Nat.div_lt_iff_lt_mul hB]
    omega
  have eq : (blocks (K := K) B rev i).card = (Ico (i.val * B) ((i.val+1)*B)).card := by
    refine card_bij (fun x _ => (orient rev x).val) (fun x hx => (iffdiv _).mp (block_mem.mp hx))
      (fun x _ y _ h => (turn rev).injective (Fin.ext h)) ?_
    intro n hn
    have hlt : n < K := by
      rw [hK]
      exact lt_of_lt_of_le (mem_Ico.mp hn).2 (Nat.mul_le_mul_right B i.isLt)
    refine ⟨orient rev (⟨n,hlt⟩ : Fin K),block_mem.mpr ?_,?_⟩
    · rw [turn rev _]
      exact (iffdiv n).mpr hn
    · rw [turn rev _]
  rw [eq,Nat.card_Ico,Nat.add_mul,one_mul,Nat.add_sub_cancel_left,mul_comm,hK]

theorem blocks_part (hK : K = 100 * B) (hB : 0 < B) (rev : Bool) (i : Fin K) :
    ∃! j, i ∈ blocks B rev j := by
  have lt : (orient rev i).val / B < 100 :=
    (Nat.div_lt_iff_lt_mul hB).mpr (by rw [← hK]; exact (orient rev i).isLt)
  exact ⟨⟨_,lt⟩,block_mem.mpr rfl,fun j hj => Fin.ext (block_mem.mp hj).symm⟩

theorem blocks_card (B : ℕ) (rev : Bool) (S : Finset (Fin K)) (i : Fin 100) :
    (blocks B rev i ∩ S).card = ((fromSet rev S).filter (fun x => x.val / B = i.val)).card := by
  refine card_bij (fun x _ => orient rev x) ?_ (fun x _ y _ h => (turn rev).injective h) ?_
  · intro x hx
    obtain ⟨hb,hs⟩ := mem_inter.mp hx
    refine mem_filter.mpr ⟨?_,block_mem.mp hb⟩
    simp [fromSet,turn rev _,hs]
  · intro x hx
    obtain ⟨hs,hb⟩ := mem_filter.mp hx
    refine ⟨orient rev x,mem_inter.mpr ⟨block_mem.mpr ?_,(mem_filter.mp hs).2⟩,turn rev x⟩
    rwa [turn rev _]

#print axioms blocks_size
#print axioms blocks_part
#print axioms blocks_card
end Gaps.Fixed
