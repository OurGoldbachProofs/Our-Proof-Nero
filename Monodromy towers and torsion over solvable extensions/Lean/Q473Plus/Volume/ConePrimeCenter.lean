import Q473Plus.Volume.LocalLeast
import Q473Plus.Volume.LocalPatch
import Q473Plus.Volume.PrimeCenterLeast

namespace Q473Plus.Volume.Cartier.RefinedCone
open scoped Classical

structure RootCoordinate {R : Type} [CommRing R] (P : Ideal R) [P.IsPrime] (y : R) where
  B : Type
  C : Type
  [bRing : CommRing B]
  [cRing : CommRing C]
  [bAlg : Algebra (Localization.AtPrime P) B]
  [flat : Module.FaithfullyFlat (Localization.AtPrime P) B]
  [cAlg : Algebra B C]
  [integral : Algebra.IsIntegral B C]
  [domain : IsDomain C]
  inj : Function.Injective (algebraMap B C)
  t : C
  n : ℕ
  hn : 0 < n
  equation : algebraMap B C (algebraMap (Localization.AtPrime P) B
    (algebraMap R (Localization.AtPrime P) y)) = t ^ n
  prime : (Ideal.span {t}).IsPrime

attribute [instance] RootCoordinate.bRing RootCoordinate.cRing RootCoordinate.bAlg
  RootCoordinate.flat RootCoordinate.cAlg RootCoordinate.integral RootCoordinate.domain

theorem RootCoordinate.least {R : Type} [CommRing R] {P : Ideal R} [P.IsPrime]
    {y : R} (E : RootCoordinate P y) :
    ∃ J, IsLeast {Q : Ideal R | Q.IsPrime ∧ Ideal.span {y} ≤ Q ∧ Q ≤ P} J :=
  least_of_kummer_at_prime (A := Localization.AtPrime P) P E.inj y E.t E.n E.hn E.equation E.prime

variable {r k d : ℕ} {L : AddSubgroup (Fin r → ℤ)} [Finite ((Fin r → ℤ) ⧸ L)]
    {v : Fin r → ℕ} (U : RefinedCone L v k d)
    {G : Type} [Group G] (T : G) {m n p : ℕ} {ε : ℚ}
    (hn : (n : ℚ) = m * ε)
    (hp : (p : ℚ) = m * (if ε * (primitiveRay L v T).length < 1 ∧
      (primitiveRay L v T).finiteRay then 1 / (primitiveRay L v T).order else 0))
    {R S ι : Type} [CommRing R] [CommRing S] [Algebra ℂ S] [IsLocalRing S]
    [Algebra (MvPolynomial (Fin d) ℂ) S] [IsScalarTower ℂ (MvPolynomial (Fin d) ℂ) S]
    [Algebra.FormallyEtale (MvPolynomial (Fin d) ℂ) S]

include hn hp in
theorem prime_center (f : R →+* S) (x : ι → R) (factor : S)
    (z : Fin d → S) (hz : ∀ i, z i = algebraMap (MvPolynomial (Fin d) ℂ) S (MvPolynomial.X i))
    (parameter : IsLocalRing.maximalIdeal S = Ideal.span {z U.a})
    (u : Fin r → Sˣ) (b : Sˣ) (residual : S)
    (fixed : Associated factor ((∏ i, toricCoordinates U.matrix z (fun k => ↑(u k)) i) ^ n *
      ((b : S) * (∏ j, z j ^ U.w U.b j)) ^ p * residual))
    (label : ε * (↑(∑ i, v i) : ℚ) < 1 → ι)
    (y : R) (P : Ideal R) [P.IsPrime]
    (root : ε * (↑(∑ i, v i) : ℚ) < 1 → RootCoordinate P y)
    (period : (Ideal.span {y}).minimalPrimes → ℕ)
    (cycle : ∀ c : (Ideal.span {y}).minimalPrimes, c.val ≤ P → period c = windingIndex L v)
    (base : ε * (↑(∑ i, v i) : ℚ) < 1 → Associated (f y) ((b : S) * ∏ j, z j ^ U.w U.b j))
    (eqn : ∀ h, Associated (x (label h))
      (cutEquation (P ∈ ⋃ l ∈ {l | MarkedIndex (orderOf T)
        ((ε * (↑(∑ i, v i) : ℚ) : ℚ) : ℝ) (period l)}, {Q : Ideal R | l.val ≤ Q}) y)) :
    Nonempty (PrimeRayCenter f ι d m ε x factor) := by
  rw [U.local_multiplier_eq T hn hp z u b residual] at fixed
  refine primeCenterOfLeast f x factor U.a z hz parameter (U.localPatch T hn hp z u b residual)
    rfl (primitiveBranch L v T label) fixed y P (fun h => (root h).least) period ?_ ?_ eqn
  · intro c hc
    refine ⟨0, ?_⟩
    rw [ray_translation_period]
    exact cycle c hc
  · intro h
    rw [← U.local_extracted_eq T hn hp z u b residual]
    exact base h

end Q473Plus.Volume.Cartier.RefinedCone
