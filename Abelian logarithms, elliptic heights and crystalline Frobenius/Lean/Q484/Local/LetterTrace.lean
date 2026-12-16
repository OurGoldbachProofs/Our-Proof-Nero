import Q484.Mixed.ReceiveNorm
import Q484.Mixed.ClosureCompatible
import Q484.Division.MarkedAbove

namespace Q484.Local
open NumberField IsDedekindDomain Q484.Division Q484.Mixed

theorem letterTrace {Base F L : Type} [Field Base] [NumberField Base]
    [Field F] [NumberField F] [Algebra Base F] [FiniteDimensional Base F]
    [NormedField L] [IsAlgClosed L] [IsUltrametricDist L] [Algebra Base L]
    (p : ℕ) [hp : Fact p.Prime] (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (hplace : place = markedPlace (algebraMap Base L))
    (x : F) {B : ℝ}
    (hx : ∀ v : ↥(primesOverFinset place (𝓞 F)),
      ‖algebraMap F (receiveField F p place v) x‖ ≤ B) :
    ‖algebraMap Base L (Algebra.trace Base F x)‖ ≤ B := by
  classical
  have h (σ : F →ₐ[Base] L) : ‖σ x‖ ≤ B := by
    have hm : markedPlace σ.toRingHom ∈ primesOverFinset place (𝓞 F) := by
      rw [hplace]
      exact markedPlace_mem (algebraMap Base L) σ.toRingHom σ.commutes hp.out hn
    let v : ↥(primesOverFinset place (𝓞 F)) := ⟨_, hm⟩
    have hc := compatible_of_residue σ (vPrime (NeZero.ne place) v) (fun _ => Iff.rfl)
    rw [receiveNorm p place v σ hn hc x]
    exact hx v
  have hb := (norm_nonneg _).trans (h (IsAlgClosed.lift : F →ₐ[Base] L))
  rw [trace_eq_sum_embeddings L]
  suffices ∀ s : Finset (F →ₐ[Base] L), ‖∑ σ ∈ s, σ x‖ ≤ B from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert σ s hs ih =>
    rw [Finset.sum_insert hs]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h σ) ih)

end Q484.Local
