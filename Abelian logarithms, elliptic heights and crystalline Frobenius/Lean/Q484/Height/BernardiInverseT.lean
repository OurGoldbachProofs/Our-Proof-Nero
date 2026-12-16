import Q484.Signed.SigmaInverse

namespace Q484.Height
open Filter Topology Q484.Signed

variable (p : ℕ) [Fact p.Prime] {W : WeierstrassCurve ℚ_[p]} {P : PowerSeries ℚ_[p]}
    (d : SigmaFormalChart W P)

theorem bernardi_inverse_t :
    ∃ l : ℚ_[p] → ℚ_[p], ContinuousAt l 0 ∧ l 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, d.parameter (l x) = x) ∧
      (∀ᶠ x in 𝓝 0, l (d.parameter x) = x) := by
  obtain ⟨_,_,_,l,hl,h0,hr,hi,_⟩ := d.inverse p
  exact ⟨l,hl.continuousAt,h0,hr,hi⟩

noncomputable def bernardiInverseT : ℚ_[p] → ℚ_[p] :=
  Classical.choose (bernardi_inverse_t p d)

theorem bernardiInverseT_spec :
    ContinuousAt (bernardiInverseT p d) 0 ∧ bernardiInverseT p d 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, d.parameter (bernardiInverseT p d x) = x) ∧
      (∀ᶠ x in 𝓝 0, bernardiInverseT p d (d.parameter x) = x) :=
  Classical.choose_spec (bernardi_inverse_t p d)

end Q484.Height
