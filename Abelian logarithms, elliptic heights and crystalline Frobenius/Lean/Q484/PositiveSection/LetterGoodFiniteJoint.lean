import Q484.Local.JointFiniteExact

namespace Q484.PositiveSection
open Q484.Local Q484.Division NumberField
open scoped NumberField Classical

theorem letterGoodFiniteJoint {K F I D S : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    (raw : S → Matrix (I × D) (I × D) F) (bad : FinitePlace F → Finset I)
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (f : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ) (B H : ℝ)
    (hf : ∀ v, 0 ≤ f v) (hB : 0 ≤ B) (hcost : ∀ q, coefficientCost q f aa ≤ H)
    (hr : ∀ (w : ↥(receivingPlaces F place)) u i, i ∉ bad w.val → ∀ k r,
      ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
        (raw u (i,k) (i,r))‖ ≤ (2 : ℝ)^B)
    (ho : ∀ v ∉ receivingPlaces F place, ∀ u i, i ∉ bad v → ∀ k r,
      v (raw u (i,k) (i,r)) ≤ (2 : ℝ)^f v) :
    let b := jointRate place p B f
    (∀ v, 0 ≤ b v) ∧
      (∀ (v : FinitePlace F) u i, i ∉ bad v → ∀ k r,
        v (raw u (i,k) (i,r)) ≤ (2 : ℝ)^b v) ∧
      ∀ q, coefficientCost q b aa ≤ H + B := by
  let accept := fun (w : ↥(receivingPlaces F place)) (i : I) => i ∉ bad w.val
  let other := fun (v : FinitePlace F) (i : I) => i ∉ bad v
  obtain ⟨hb,hc,he⟩ := jointFiniteExact place p accept other f aa B H hf hB hcost
    (fun i z => ∃ u k r, raw u (i,k) (i,r) = z)
    (by rintro w i hi _ ⟨u,k,r,rfl⟩; exact hr w u i hi k r)
    (by rintro v hv i hi _ ⟨u,k,r,rfl⟩; exact ho v hv u i hi k r)
  refine ⟨hb,?_,hc⟩
  intro v u i hi k r
  refine he v i ?_ _ ⟨u,k,r,rfl⟩
  by_cases hv : v ∈ receivingPlaces F place
  · exact (jointGood_accept place accept other ⟨v,hv⟩ i).mpr hi
  · rw [jointGood_other place accept other v hv]
    exact hi

end Q484.PositiveSection
