import HistoryInitial
import InitialGood

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical
noncomputable section
variable {α ι : Type} [LinearOrder α] [OrderBot α] [Fintype ι]

/-- Coordinate hypotheses of R001 Lemma 3. The right coordinate used for
    coverage need not maximize the height of y. -/
structure Seed (ht : ι → α) (rk : ι → ι → α) (F : ι → ι → Set ι)
    (side : ι → Option Bool) (x y : ι → ℚ) (xi zeta : ι) : Prop where
  left : side xi = some false
  right : side zeta = some true
  useLeft : x xi ≠ 0
  useRight : y zeta ≠ 0
  lowRoot : rank ht rk (rootCoords side) < ht xi
  highRight : ∀ i, side i ≠ some true → ht i < height ht y
  strong : ∀ b, side b = some true → ∀ k, ht k ≤ rk xi b
  coverage : ∀ i, side i = none → i ∈ F xi zeta

variable {ht : ι → α} {rk : ι → ι → α} {F : ι → ι → Set ι}
  {side : ι → Option Bool} {x y : ι → ℚ} {xi zeta : ι}

theorem Seed.pair (s : Seed ht rk F side x y xi zeta) (b : ι)
    (hb : side b = some true) (k : ι) : ht k ≤ rank ht rk {xi,b} := by
  have ne : xi ≠ b := by
    intro h
    have e := s.left
    rw [h,hb] at e
    contradiction
  exact (s.strong b hb k).trans (ranked_pair_le ht rk xi b ne)

theorem Seed.reserved (s : Seed ht rk F side x y xi zeta)
    (D : Finset ι) (use : xi ∈ D) (i : ι) (root : side i = none) :
    ht i < rank ht rk D := by
  have hi : i ∈ rootCoords side := Finset.mem_filter.mpr ⟨Finset.mem_univ i, root⟩
  exact lt_of_le_of_lt (ht_le_rank ht rk hi) (s.lowRoot.trans_le (ht_le_rank ht rk use))

theorem Seed.no_cross_offset (s : Seed ht rk F side x y xi zeta)
    (D : Finset ι) (use : xi ∈ D) (k : ι) (small : rank ht rk D < ht k) :
    ∀ b ∈ D, side b ≠ some true := by
  intro b hb he
  have sub : ({xi,b} : Finset ι) ⊆ D := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact use
    · exact hb
  exact small.not_ge ((s.pair b he k).trans (rank_mono ht rk sub))

#print axioms Seed.pair
#print axioms Seed.no_cross_offset
end
end E949.History

