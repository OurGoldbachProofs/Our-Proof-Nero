import Q484.Local.JointFiniteBudget

namespace Q484.Local
open NumberField Q484.Division IsDedekindDomain
open scoped Classical

variable {K F I : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (place : Ideal (𝓞 K)) [place.IsMaximal]

noncomputable def jointRate (p : ℕ) (B : ℝ) (f : FinitePlace F → ℝ) (l : FinitePlace F) : ℝ :=
  if l ∈ receivingPlaces F place then receivingCost p B l else f l

theorem jointRate_receive (p : ℕ) (B : ℝ) (f : FinitePlace F → ℝ)
    (v : ↥(primesOverFinset place (𝓞 F))) :
    jointRate place p B f (FinitePlace.mk (vPrime (NeZero.ne place) v)) =
      receivingCost p B (FinitePlace.mk (vPrime (NeZero.ne place) v)) :=
  if_pos ((receivingIndex F place v).property)

theorem jointFiniteExact (p : ℕ) [Fact p.Prime] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (accept : ↥(receivingPlaces F place) → I → Prop)
    (other : FinitePlace F → I → Prop)
    (f : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ) (B H : ℝ)
    (hf : ∀ l, 0 ≤ f l) (hB : 0 ≤ B)
    (hcost : ∀ s, coefficientCost s f a ≤ H)
    (entry : I → F → Prop)
    (hr : ∀ (w : ↥(receivingPlaces F place)) i, accept w i → ∀ z, entry i z →
      ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w)) z‖ ≤ (2 : ℝ)^B)
    (ho : ∀ l ∉ receivingPlaces F place, ∀ i, other l i → ∀ z, entry i z → l z ≤ (2 : ℝ)^f l) :
    let b := jointRate place p B f
    (∀ l, 0 ≤ b l) ∧ (∀ s, coefficientCost s b a ≤ H + B) ∧
      ∀ l i, jointGood place accept other l i → ∀ z, entry i z → l z ≤ (2 : ℝ)^b l := by
  intro b
  refine ⟨?_,?_,?_⟩
  · intro l
    unfold b jointRate
    split
    · exact receivingCost_nonneg p hB l
    · exact hf l
  · intro s
    refine le_trans ?_ ((receivingCost_add p hB s f a).trans (add_le_add (hcost s) le_rfl))
    unfold coefficientCost
    refine add_le_add (Finset.sum_le_sum fun l _ =>
      div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) le_rfl
    unfold b jointRate
    split
    · exact le_add_of_nonneg_left (hf l)
    · exact le_add_of_nonneg_right (receivingCost_nonneg p hB l)
  · intro l i hi z hz
    by_cases hl : l ∈ receivingPlaces F place
    · let w : ↥(receivingPlaces F place) := ⟨l,hl⟩
      have h := receivingCost_bound p place ((receivingIndex F place).symm w) z B
        (hr w i ((jointGood_accept place accept other w i).mp hi) z hz)
      rw [receivingIndex_val] at h
      simpa only [b, jointRate, if_pos hl] using h
    · rw [jointGood_other place accept other l hl] at hi
      simpa only [b, jointRate, if_neg hl] using ho l hl i hi z hz

end Q484.Local
