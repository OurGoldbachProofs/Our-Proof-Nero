import Q484.Quant.DiscPlaces
import Q484.Division.Places
import Q484.Quant.WordEntry

namespace Q484.Quant
open NumberField IsDedekindDomain Q484.Division

theorem word_places {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [hp : Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (F : Type) [Field F] [NumberField F] [Algebra Base F] :
    (primesOverFinset place (𝓞 F)).card ≤ Module.finrank ℚ F := by
  apply disc_places p F (by simp [hp.out.ne_zero])
  intro v hv
  have hv' : v.IsPrime := ((mem_primesOverFinset_iff (NeZero.ne place) (𝓞 F)).mp hv).1
  exact ⟨hv', placeAbove_liesOver_int (F := F) (NeZero.ne place) ⟨v,hv⟩ inferInstance⟩

end Q484.Quant
