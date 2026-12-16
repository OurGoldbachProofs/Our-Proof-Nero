import Q484.Division.Places

open NumberField IsDedekindDomain Q484.Division
open scoped Classical

namespace Q484.Local
noncomputable section

variable {K : Type} [Field K] [NumberField K]
    (F : Type) [Field F] [NumberField F] [Algebra K F]
    (place : Ideal (𝓞 K)) [place.IsMaximal]

def placeIndex : ↥(primesOverFinset place (𝓞 F)) ↪ FinitePlace F where
  toFun v := FinitePlace.mk (vPrime (NeZero.ne place) v)
  inj' := by
    intro v w h
    have he := FinitePlace.mk_eq_iff.mp h
    exact Subtype.ext (congrArg (fun p : HeightOneSpectrum (𝓞 F) => p.asIdeal) he)

def receivingPlaces : Finset (FinitePlace F) := Finset.univ.map (placeIndex F place)

theorem receivingPlaces_card :
    (receivingPlaces F place).card = (primesOverFinset place (𝓞 F)).card := by
  simp [receivingPlaces]

def receivingIndex : ↥(primesOverFinset place (𝓞 F)) ≃ ↥(receivingPlaces F place) :=
  Equiv.ofBijective
    (fun v => (⟨placeIndex F place v, Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩ :
      ↥(receivingPlaces F place))) (by
        constructor
        · intro v w h
          exact (placeIndex F place).injective (congrArg Subtype.val h)
        · intro w
          obtain ⟨v, _, hv⟩ := Finset.mem_map.mp w.property
          exact ⟨v, Subtype.ext hv⟩)

theorem receivingIndex_val (w : ↥(receivingPlaces F place)) :
    FinitePlace.mk (vPrime (NeZero.ne place) ((receivingIndex F place).symm w)) = w.val :=
  congrArg Subtype.val ((receivingIndex F place).apply_symm_apply w)

end
end Q484.Local
