import Q484.Division.ReceiveFW
import Q484.Quant.StationCharge

namespace Q484.Quant
open NumberField IsDedekindDomain Q484.Division Q484.Upper

variable {Base : Type} [Field Base] [NumberField Base]
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]

theorem station_sample_nonempty (G : Type) [Field G] [Algebra G F]
    [FiniteDimensional G F] [Algebra G ℂ] (ι : Type) (n : ℕ) :
    Nonempty (↥(primesOverFinset place (𝓞 F)) × (ι → Fin (n + 1)) × (F →ₐ[G] ℂ)) := by
  obtain ⟨v,hv⟩ := placesAbove_nonempty (F := F) (NeZero.ne place)
  exact ⟨⟨v,hv⟩, fun _ => 0, IsAlgClosed.lift⟩

theorem station_receive (p : ℕ) [Fact p.Prime]
    [hw : place.LiesOver (Ideal.span {(p : ℤ)})]
    (ι : Type) (n bits : ℕ) (mass : ℝ) (hb : (bits : ℝ) ≤ mass) :
    (∀ v : ↥(primesOverFinset place (𝓞 F)), ∀ _ : ι,
      Function.Injective (fun i : Fin n =>
        algebraMap F (receiveField F p place v) (i.val : F))) ∧
    (∀ v : ↥(primesOverFinset place (𝓞 F)),
      (‖algebraMap F (receiveField F p place v) (2 : F)‖⁻¹)^bits ≤ (2 : ℝ)^mass) ∧
    (∀ v ∈ primesOverFinset place (𝓞 F), v.IsMaximal ∧
      v.LiesOver (Ideal.span {(p : ℤ)})) := by
  refine ⟨?_, fun v => station_bit_bound p (algebraMap F (receiveField F p place v)) hb, ?_⟩
  · intro v _ i j he
    apply Fin.ext
    exact Nat.cast_injective (R := F) ((algebraMap F (receiveField F p place v)).injective he)
  · intro v hv
    exact ⟨receive_places_maximal F place v hv,
      placeAbove_liesOver_int (F := F) (NeZero.ne place) ⟨v,hv⟩ hw⟩

end Q484.Quant
