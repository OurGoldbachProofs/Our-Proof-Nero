import Q484.Division.ReceivePadic
import Q484.Local.FullBall

namespace Q484.Division
open NumberField IsDedekindDomain Q484.Local
noncomputable section
variable {Base : Type} [Field Base] [NumberField Base]
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    (p : ℕ) [Fact p.Prime]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]

theorem receive_places_maximal : ∀ v ∈ primesOverFinset place (𝓞 F), v.IsMaximal :=
  fun v hv => placeAbove_maximal (F := F) (NeZero.ne place) ⟨v, hv⟩

theorem receive_places_ne_bot : ∀ v ∈ primesOverFinset place (𝓞 F), v ≠ ⊥ :=
  fun v hv => placeAbove_ne_bot (F := F) (NeZero.ne place) ⟨v, hv⟩

theorem receive_weight (v : ↥(primesOverFinset place (𝓞 F))) :
    ballWeight p (vPrime (NeZero.ne place) v) ≤ 1 :=
  ballWeight_le_one p _

theorem receive_fw (fw : complexBallApproximation F) (modOrder : ℕ) :
    ∀ (v : ↥(primesOverFinset place (𝓞 F))) (z : receiveField F p place v), ‖z‖ ≤ 1 →
      ∀ rowBound : ℝ, ballThreshold F ≤ rowBound +
        ballWeight p (vPrime (NeZero.ne place) v) * (-Real.log ((p : ℝ) ^ modOrder)) →
        ∃ x : F, (∀ l : HeightOneSpectrum (𝓞 F),
          l ≠ vPrime (NeZero.ne place) v → l.valuation F x ≤ 1) ∧
          ‖algebraMap F (receiveField F p place v) x - z‖ ≤
            ‖(p : receiveField F p place v) ^ modOrder‖ ∧
          ∀ τ : F →+* ℂ, ‖τ x‖ ≤ Real.exp rowBound :=
  ballPlaces (receiveField F p place) p modOrder (vPrime (NeZero.ne place))
    (receive_compatible F p place) (receive_dense F p place) (receive_ultra F p place)
    fw.real.finite

end
end Q484.Division
