import Q484.Mixed.ClosureCompatible
import Q484.Mixed.ReceiveNorm

namespace Q484.Local
open NumberField IsDedekindDomain Q484.Division Q484.Mixed

variable (K F L : Type) [Field K] [NumberField K] [Field F] [NumberField F]
  [Algebra K F] [FiniteDimensional K F] [NormedField L] [Algebra K L]
  [IsAlgClosed L] [IsUltrametricDist L] (p : ℕ) [hp : Fact p.Prime]

theorem placeEmbedding (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L)) :
    ∃ σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L),
      (∀ v x, ‖σ v x‖ ≤ 1 → (vPrime (NeZero.ne place) v).valuation F x ≤ 1) ∧
      (∀ v x, ‖σ v x‖ = ‖algebraMap F (receiveField F p place v) x‖) := by
  have hex (v : ↥(primesOverFinset place (𝓞 F))) :
      ∃ σ : F →ₐ[K] L, ∀ x : F, ‖σ x‖ ≤ 1 → (vPrime (NeZero.ne place) v).valuation F x ≤ 1 := by
    have : (vPrime (NeZero.ne place) v).asIdeal.LiesOver (markedPlace (algebraMap K L)) := by
      rw [← heq]
      exact placeAbove_liesOver (NeZero.ne place) v
    exact exists_marked_embedding (K := K) (L := L) (vPrime (NeZero.ne place) v)
  choose σ hσ using hex
  exact ⟨σ, hσ, fun v => receiveNorm p place v (σ v) hn (hσ v)⟩

theorem markedPlaceEmbedding (hn : ‖(p : L)‖ = (p : ℝ)⁻¹) :
    let place := markedPlace (algebraMap K L)
    letI : place.IsMaximal := markedPlace_isMaximal (algebraMap K L) hp.out hn
    letI : place.LiesOver (Ideal.span {(p : ℤ)}) := markedPlace_liesOver (algebraMap K L) hp.out hn
    ∃ σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L),
      (∀ v x, ‖σ v x‖ ≤ 1 → (vPrime (NeZero.ne place) v).valuation F x ≤ 1) ∧
      (∀ v x, ‖σ v x‖ = ‖algebraMap F (receiveField F p place v) x‖) := by
  intro place
  have : place.IsMaximal := markedPlace_isMaximal (algebraMap K L) hp.out hn
  have : place.LiesOver (Ideal.span {(p : ℤ)}) := markedPlace_liesOver (algebraMap K L) hp.out hn
  exact placeEmbedding K F L p hn place rfl

end Q484.Local
