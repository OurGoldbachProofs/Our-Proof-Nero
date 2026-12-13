import Slice
import HistorySupport

/-! Keep a common ambient coordinate type and pad the restricted vectors with zero.
A comparison table need agree only on the coordinates which were retained. -/
namespace E949.Restriction

open E949.Ranked

variable {ι α β : Type} [Fintype ι]
  [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]
  {h : ι → α} {r : ι → ι → α} {k : ι → β} {q : ι → ι → β}
  {E : Set ι} {S U : Set (ι → ℚ)} {p x y : ι → ℚ} {j : ι} {a b : ℚ}

def Preserves (E : Set ι) (h : ι → α) (r : ι → ι → α)
    (k : ι → β) (q : ι → ι → β) : Prop :=
  ∀ j ∈ E, ∀ D : Finset ι, (∀ i ∈ D, i ∈ E) →
    rank h r D < h j → rank k q D < k j

theorem reflect_mid (carried : Carried E S) (table : Preserves E h r k q)
    (small : MidRule k q S) : MidRule h r S := by
  intro s hs t ht trigger
  apply small s hs t ht
  have diff : ∀ i ∈ nz (s-t), i ∈ E := by
    intro i hi
    by_contra outside
    exact mem_nz.mp hi (by
      rw [Pi.sub_apply, carried s hs i outside, carried t ht i outside, sub_self])
  by_contra! upper
  apply (not_le_of_gt trigger)
  unfold height
  apply Finset.sup_le
  intro i hi
  by_contra! high
  have he : i ∈ E := by
    by_contra outside
    exact mem_nz.mp hi (carried s hs i outside)
  have bound : k i ≤ rank k q (nz (s-t)) :=
    le_trans (Finset.le_sup (f := k) hi) upper
  exact (not_le_of_gt (table i he _ diff high)) bound

theorem reflect_good (carried : Carried E S) (table : Preserves E h r k q)
    (small : (∀ s ∈ S, ∀ t ∈ S, s + t ∉ S) ∧ MidRule k q S) :
    (∀ s ∈ S, ∀ t ∈ S, s + t ∉ S) ∧ MidRule h r S :=
  ⟨small.1, reflect_mid carried table small.2⟩

/-- Recover the entire witness and its strict rank comparison after restriction.
The other witness data (mix trees and signs) do not mention the table. -/
theorem restrict_danger (carried : Carried E S) (table : Preserves E h r k q)
    (small : MidRule k q S) (sym : ∀ s ∈ S, -s ∈ S)
    (free : ∀ s ∈ S, ∀ t ∈ S, s+t ∉ S)
    (hj : p j ≠ 0) (low : rank h r (active U) < h j)
    (hu : U.Nonempty) (hp : ∀ u ∈ U, p + u ∈ S) (neg : p ∉ S)
    (hx : Mix p U x a) (hy : Mix p U y b) (hd : x - y ∈ S) :
    j ∈ E ∧ Supported E p ∧ Carried E U ∧ rank k q (active U) < k j := by
  obtain ⟨keep, vanish⟩ := support_restrict h r (reflect_mid carried table small)
    sym free hj low hu hp neg hx hy hd E (carried _ hd)
    (fun i hi u hu' => carried _ (hp u hu') i hi)
  refine ⟨keep, fun i hi => (vanish i hi).1,
    fun u hu' i hi => (vanish i hi).2 u hu', table j keep _ ?_ low⟩
  intro i hi
  obtain ⟨u, hu', hn⟩ := mem_active.mp hi
  by_contra outside
  exact hn ((vanish i outside).2 u hu')

#print axioms reflect_good
#print axioms restrict_danger

end E949.Restriction
