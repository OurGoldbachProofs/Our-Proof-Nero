import Mathlib

namespace Q484.Height
open NumberField IsLocalRing

theorem uniformizer_index {K F O : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] [CommRing O] [IsLocalRing O]
    (v : Ideal (𝓞 K)) [v.IsMaximal] (w : Ideal (𝓞 F)) [w.IsMaximal] [w.LiesOver v]
    (i : 𝓞 F →+* O) (hi : w ≤ Ideal.comap i (maximalIdeal O))
    (hx : ∃ x ∈ v, i (algebraMap (𝓞 K) (𝓞 F) x) ∉ maximalIdeal O ^ 2) :
    v.ramificationIdx' w = 1 := by
  have hne := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w (NeZero.ne v)
  by_contra h
  have htwo : 2 ≤ v.ramificationIdx' w := by omega
  have hsub : Ideal.map (algebraMap (𝓞 K) (𝓞 F)) v ≤ w ^ 2 :=
    Ideal.le_pow_ramificationIdx'.trans (Ideal.pow_le_pow_right htwo)
  have hs : w ^ 2 ≤ Ideal.comap i (maximalIdeal O ^ 2) := by
    apply Ideal.map_le_iff_le_comap.mp
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hi) 2
  obtain ⟨x, hxv, hx⟩ := hx
  exact hx (hs (hsub (Ideal.mem_map_of_mem _ hxv)))

end Q484.Height

