import Q484.Projection.FibreTrace

namespace Q484.Projection
open Module MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem fibre_trace_bound_sum {F : Type} [Field F] [Algebra F ℂ]
    {ι σ B K L : Type} [Fintype ι] [CommRing B] [Algebra F B]
    [Algebra (MvPolynomial σ F) B] [IsScalarTower F (MvPolynomial σ F) B]
    [Module.Finite (MvPolynomial σ F) B]
    [Field K] [Field L] [Algebra (MvPolynomial σ F) K] [IsFractionRing (MvPolynomial σ F) K]
    [Algebra B L] [Algebra K L] [Algebra (MvPolynomial σ F) L]
    [IsScalarTower (MvPolynomial σ F) K L] [IsScalarTower (MvPolynomial σ F) B L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (y : ι → B) (c : ι → ℂ) (f : ι → MvPolynomial σ F)
    (hf : ∀ i, algebraMap (MvPolynomial σ F) K (f i) = Algebra.trace K L (algebraMap B L (y i)))
    (r C : ℝ) (hb : ∀ ev : B →ₐ[F] ℂ,
      (∀ i : σ, ‖ev (algebraMap (MvPolynomial σ F) B (X i))‖ ≤ r) →
      ‖∑ i, c i * ev (y i)‖ ≤ C)
    (t : σ → ℂ) (ht : ∀ i, ‖t i‖ ≤ r) :
    ‖∑ i, c i * MvPolynomial.eval₂ (algebraMap F ℂ) t (f i)‖ ≤ (finrank K L : ℝ) * C := by
  classical
  let p : MvPolynomial σ F →ₐ[F] ℂ := aeval t
  obtain ⟨ev, hev, hsum⟩ := fibreTraceDecomposition (B := B) (K := K) (L := L) p.toRingHom
  have hbound (s : L →ₐ[K] AlgebraicClosure K) : ‖∑ i, c i * ev s (y i)‖ ≤ C := by
    let e : B →ₐ[F] ℂ := {
      (ev s) with
      commutes' := fun a => by
        change ev s (algebraMap F B a) = algebraMap F ℂ a
        rw [IsScalarTower.algebraMap_apply F (MvPolynomial σ F) B, hev]
        exact p.commutes a }
    apply hb e
    intro i
    change ‖ev s (algebraMap (MvPolynomial σ F) B (X i))‖ ≤ r
    rw [hev]
    change ‖aeval t (X i : MvPolynomial σ F)‖ ≤ r
    rw [aeval_X]
    exact ht i
  change ‖∑ i, c i * p.toRingHom (f i)‖ ≤ _
  have he (i : ι) := hsum (y i) (f i) (hf i)
  simp_rw [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun s _ => hbound s)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, AlgHom.card]

end Q484.Projection
