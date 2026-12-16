import Q484.Local.ReceivingCost
import Q484.Local.PlaceIndex

namespace Q484.Local
open NumberField Q484.Division IsDedekindDomain
open scoped Classical

variable {K F I : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (place : Ideal (𝓞 K)) [place.IsMaximal]

noncomputable def jointGood (accept : ↥(receivingPlaces F place) → I → Prop)
    (other : FinitePlace F → I → Prop) (l : FinitePlace F) (i : I) : Prop :=
  if hl : l ∈ receivingPlaces F place then accept ⟨l,hl⟩ i else other l i

theorem jointGood_accept (accept : ↥(receivingPlaces F place) → I → Prop)
    (other : FinitePlace F → I → Prop) (w : ↥(receivingPlaces F place)) (i : I) :
    jointGood place accept other w.val i ↔ accept w i := by
  simp [jointGood, w.property]

theorem jointGood_other (accept : ↥(receivingPlaces F place) → I → Prop)
    (other : FinitePlace F → I → Prop) (l : FinitePlace F)
    (h : l ∉ receivingPlaces F place) : jointGood place accept other l = other l := by
  funext i
  simp [jointGood, h]

theorem jointFiniteBudget (p : ℕ) [Fact p.Prime] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (accept : ↥(receivingPlaces F place) → I → Prop)
    (other : FinitePlace F → I → Prop)
    (f : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ) (B H : ℝ)
    (hf : ∀ l, 0 ≤ f l) (hB : 0 ≤ B)
    (hcost : ∀ s, coefficientCost s f a ≤ H)
    (entry : I → F → Prop)
    (hr : ∀ (w : ↥(receivingPlaces F place)) i, accept w i → ∀ z, entry i z →
      ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w)) z‖ ≤ (2 : ℝ)^B)
    (ho : ∀ l ∉ receivingPlaces F place, ∀ i, other l i → ∀ z, entry i z → l z ≤ (2 : ℝ)^f l) :
    let b := fun l => f l + receivingCost p B l
    (∀ l, 0 ≤ b l) ∧ (∀ s, coefficientCost s b a ≤ H + B) ∧
      ∀ l i, jointGood place accept other l i → ∀ z, entry i z → l z ≤ (2 : ℝ)^b l := by
  intro b
  refine ⟨fun l => add_nonneg (hf l) (receivingCost_nonneg p hB l),
    fun s => (receivingCost_add p hB s f a).trans (add_le_add (hcost s) le_rfl), ?_⟩
  intro l i hi z hz
  by_cases hl : l ∈ receivingPlaces F place
  · let w : ↥(receivingPlaces F place) := ⟨l,hl⟩
    have h := receivingCost_bound p place ((receivingIndex F place).symm w) z B
      (hr w i ((jointGood_accept place accept other w i).mp hi) z hz)
    rw [receivingIndex_val] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_add_of_nonneg_left (hf l)))
  · rw [jointGood_other place accept other l hl] at hi
    exact (ho l hl i hi z hz).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_add_of_nonneg_right (receivingCost_nonneg p hB l)))

end Q484.Local
