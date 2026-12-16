import Q473Plus.Effect.LargeGapActions
import Q473Plus.Effect.SmallGapActions
import Q473Plus.Effect.ActionBlock

namespace Q473Plus.Effect.RankTables

open Matrix

variable {i j r k : ℕ}

abbrev Actions (k r : ℕ) := Fin k → Matrix (Fin r) (Fin r) ℤ

def indices (h : i + j = r) : Fin i ⊕ Fin j ≃ Fin r :=
  finSumFinEquiv.trans (finCongr h)

def combine (h : i + j = r) (A : Actions k i) (B : Actions k j) : Actions k r :=
  fun t => Matrix.of fun x y =>
    fromBlocks (A t) 0 0 (B t) ((indices h).symm x) ((indices h).symm y)

def tables (k M Δ : ℕ) [NeZero Δ] : ℕ → (r : ℕ) → Finset (Actions k r)
  | 0, r => SmallGap.actionTables k r M
  | fuel + 1, r =>
    SmallGap.actionTables k r M ∪ (Finset.range r).biUnion fun i =>
      (Finset.range r).biUnion fun j =>
        if h : i + j = r then
          (tables k M Δ fuel i).biUnion fun A =>
            (tables k M Δ fuel j).biUnion fun B =>
              LargeGap.actionTables Δ (combine h A B)
        else ∅

def blocks (k M Δ maxRank : ℕ) [NeZero Δ] : List ActionLists.Block :=
  (List.range (maxRank + 1)).map fun r => ActionBlock.block (tables k M Δ r r)

theorem block_mem (k M Δ : ℕ) [NeZero Δ] {maxRank : ℕ} (hr : r ≤ maxRank) :
    ActionBlock.block (tables k M Δ r r) ∈ blocks k M Δ maxRank :=
  List.mem_map.mpr ⟨r, List.mem_range.mpr (Nat.lt_succ_of_le hr), rfl⟩

theorem of_small {M Δ fuel : ℕ} [NeZero Δ] {A : Actions k r}
    (h : A ∈ SmallGap.actionTables k r M) : A ∈ tables k M Δ fuel r := by
  cases fuel with
  | zero => exact h
  | succ n => rw [tables]; exact Finset.mem_union_left _ h

theorem of_large {M Δ fuel : ℕ} [NeZero Δ] {A : Actions k i} {B : Actions k j}
    (hi : i < r) (hj : j < r) (h : i + j = r)
    (hA : A ∈ tables k M Δ fuel i) (hB : B ∈ tables k M Δ fuel j)
    {Y : Actions k r} (hY : Y ∈ LargeGap.actionTables Δ (combine h A B)) :
    Y ∈ tables k M Δ (fuel + 1) r := by
  rw [tables]
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, ?_⟩⟩)
  rw [dif_pos h]
  exact Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_biUnion.mpr ⟨B, hB, hY⟩⟩

end Q473Plus.Effect.RankTables
