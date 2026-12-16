import Q484.Upper.NodeLocal
import Q484.Division.LocalRing
import Q484.Criterion.EnlargedMember
import Q484.Criterion.OriginalOutside

namespace Q484.TraceFull
open NumberField IsDedekindDomain Q484.Upper Q484.Criterion Q484.Spectral
open scoped NumberField

variable {F J : Type} [Field F] [NumberField F]

theorem nodeRing_hr {L : Type} [NormedField L]
    (v : HeightOneSpectrum (𝓞 F)) (e : F →+* L)
    (h : ∀ x, ‖e x‖ ≤ 1 → v.valuation F x ≤ 1)
    (x : F) (hx : ‖e x‖ ≤ 1) : x ∈ nodeRing F v.asIdeal :=
  fun _ => (Q484.Division.valuation_le_one_iff_denominator v x).mp (h x hx)

/-- The selected primes alone occur in the inverted factor of the enlarged ideal. -/
theorem nodeRing_outside (q : ℕ) (s : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ)
    (hs : ∀ v ∈ s, v.IsMaximal) (hn : ∀ v ∈ s, v ≠ ⊥)
    (ξ : F) (A : J → F) (h : ∀ j, ξ * A j ∈ enlargedIdeal q s e)
    (m : Ideal (𝓞 F)) (hm : m.IsMaximal) (ho : m ∉ s) (j : J) :
    localMultiple (2 ^ q) (nodeRing F m : Set F) (ξ * A j) := by
  obtain ⟨η,hη,he⟩ := enlarged_member q s e _ (h j)
  rw [he]
  exact original_outside q s e hs
    (Finset.prod_ne_zero_iff.mpr fun v hv => pow_ne_zero _ (hn v hv))
    (nodeRing F) (nodeRing_loc F) η hη m hm ho

end Q484.TraceFull
