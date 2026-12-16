import Q484.Local.IncidenceCertificate

namespace Q484.Projection
open MvPolynomial

theorem shift_power {K R σ T B : Type} [Field K] [CommRing R] [Algebra K R]
    [Finite σ] [Fintype T] [Fintype B]
    (q : MvPolynomial σ K →ₐ[K] R) (hq : Function.Surjective q)
    (G : Ideal R) (y : T → MvPolynomial σ K) (H : B → MvPolynomial σ K)
    (vanish : ∀ (F : Type) [Field F] [Algebra K F] (ev : R →ₐ[K] F),
      (∀ p ∈ G, ev p = 0) → (∀ r, ev (q (y r)) = 0) → ∀ b, ev (q (H b)) = 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : B → T → MvPolynomial σ K,
      ∀ b, q (H b ^ m - ∑ r, a b r * y r) ∈ G := by
  apply Q484.Local.incidence_certificate (AlgebraicClosure K) (G.comap q.toRingHom) y H
  intro z hz hy b
  have hk : RingHom.ker q.toRingHom ≤ RingHom.ker (aeval z : MvPolynomial σ K →ₐ[K]
      AlgebraicClosure K).toRingHom := by
    intro p hp
    change q p = 0 at hp
    apply hz p
    change q p ∈ G
    rw [hp]
    exact G.zero_mem
  let ev := q.liftOfSurjective hq (aeval z) hk
  have he (p : MvPolynomial σ K) : ev (q p) = aeval z p :=
    AlgHom.liftOfSurjective_apply q hq (aeval z) hk p
  rw [← he]
  refine vanish (AlgebraicClosure K) ev ?_ ?_ b
  · intro p hp
    obtain ⟨w, rfl⟩ := hq p
    rw [he]
    exact hz w hp
  · intro r
    rw [he]
    exact hy r

end Q484.Projection
