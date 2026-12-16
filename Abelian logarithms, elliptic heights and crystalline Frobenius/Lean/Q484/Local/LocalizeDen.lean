import Q484.Division.LocalRing

namespace Q484.Local
open NumberField IsDedekindDomain Finset

theorem localizeDen {F X : Type*} [Field F] [NumberField F] [Fintype X]
    (v : HeightOneSpectrum (𝓞 F)) (u : X → F) (h : ∀ x, v.valuation F (u x) ≤ 1) :
    ∃ a : 𝓞 F, a ∉ v.asIdeal ∧ ∃ y : X → 𝓞 F, ∀ x,
      algebraMap (𝓞 F) F a * u x = algebraMap (𝓞 F) F (y x) := by
  classical
  choose b hb c hc using fun x =>
    (Q484.Division.valuation_le_one_iff_denominator v (u x)).mp (h x)
  refine ⟨∏ x, b x, ?_, fun x => (∏ i ∈ univ.erase x, b i) * c x, ?_⟩
  · change (∏ x, b x) ∈ v.asIdeal.primeCompl
    exact v.asIdeal.primeCompl.prod_mem (fun x _ => hb x)
  · intro x
    rw [← Finset.prod_erase_mul _ b (mem_univ x), map_mul, mul_assoc, hc x, map_mul]

end Q484.Local
