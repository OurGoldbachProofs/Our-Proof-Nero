import Q473Plus.Volume.CenterLift

namespace Q473Plus.Volume.Cartier.RefinedCone

open MvPolynomial
open scoped Classical

variable {r k d : ℕ} {L : AddSubgroup (Fin r → ℤ)} [Finite ((Fin r → ℤ) ⧸ L)]
    {v : Fin r → ℕ} (U : RefinedCone L v k d)
    {R : Type} [CommRing R] [Algebra ℂ R]
    (g : MvPolynomial (Fin k) ℂ →ₐ[ℂ] R)
    (f : R →ₐ[ℂ] MvPolynomial (Fin d) ℂ)
    {G ι : Type} [Group G] (T : G) {m n p : ℕ} {ε : ℚ}
    (hn : (n : ℚ) = m * ε)
    (hp : (p : ℚ) = m * (if ε * (primitiveRay L v T).length < 1 ∧
      (primitiveRay L v T).finiteRay then 1 / (primitiveRay L v T).order else 0))

theorem marked_equation
    (comm : f.comp g = toricMap U.w X (fun _ => 1))
    (residual : MvPolynomial (Fin d) ℂ)
    (D : BranchData (primitiveRay L v T) ε ι)
    {J : Ideal R} (least : IsLeast {Q : Ideal R | Q.IsPrime ∧ g (X U.b) ∈ Q} J)
    (period : (Ideal.span ({g (X U.b)} : Set R)).minimalPrimes → ℕ)
    (cycle : ∀ c : (Ideal.span ({g (X U.b)} : Set R)).minimalPrimes, c.val ≤ U.liftCenter f →
      ∃ sheet : (Fin D.rank → ℤ) ⧸ D.L, period c =
        Function.minimalPeriod (Equiv.addLeft (D.v : (Fin D.rank → ℤ) ⧸ D.L)) sheet)
    (openPart : Prop)
    (inside : openPart ↔ U.liftCenter f ∈ ⋃ l ∈ {l |
        MarkedIndex D.s ((ε * (primitiveRay L v T).length : ℚ) : ℝ) (period l)},
        {Q : Ideal R | l.val ≤ Q}) :
    Associated (f (cutEquation openPart (g (X U.b))))
      (if D.selected then (U.patch T hn hp residual).extracted else 1) := by
  obtain ⟨c, hc, unique⟩ := U.unique_branch g f comm least
  obtain ⟨sheet, hsheet⟩ := cycle c hc
  apply branch_center_equation (U.patch T hn hp residual) D f.toRingHom
    (g (X U.b)) openPart (U.liftCenter f)
    (fun l : (Ideal.span ({g (X U.b)} : Set R)).minimalPrimes => {Q : Ideal R | l.val ≤ Q})
    period c hc unique sheet hsheet inside
  change Associated ((f.comp g) (X U.b)) _
  rw [comm, U.extracted_eq T hn hp residual]

end Q473Plus.Volume.Cartier.RefinedCone
