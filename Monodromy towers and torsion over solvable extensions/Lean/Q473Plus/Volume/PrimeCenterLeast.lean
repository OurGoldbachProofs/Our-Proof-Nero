import Q473Plus.Volume.PrimeCenterBranch
import Q473Plus.Volume.BranchIdeal
import Q473Plus.Volume.PrimeRayCenter
import Q473Plus.Volume.BranchCenter
import Q473Plus.Volume.EtaleParameters

namespace Q473Plus.Volume.Cartier

open scoped Classical

variable {R S ι : Type} [CommRing R] [CommRing S] [Algebra ℂ S] [IsLocalRing S]
    {d m : ℕ} {ε : ℚ} [Algebra (MvPolynomial (Fin d) ℂ) S]
    [IsScalarTower ℂ (MvPolynomial (Fin d) ℂ) S]
    [Algebra.FormallyEtale (MvPolynomial (Fin d) ℂ) S]

theorem primeCenterOfLeast {ray : Ray} (f : R →+* S) (x : ι → R)
    (factor : S) (j : Fin d)
    (z : Fin d → S) (hz : ∀ i, z i = algebraMap (MvPolynomial (Fin d) ℂ) S (MvPolynomial.X i))
    (parameter : IsLocalRing.maximalIdeal S = Ideal.span {z j})
    (patch : ToricPatch ray m ε S) (center : patch.z patch.a = z j)
    (D : BranchData ray ε ι)
    (hf : Associated factor patch.multiplier)
    (y : R) (P : Ideal R) [P.IsPrime]
    (least : ε * ray.length < 1 → ∃ J, IsLeast
      {Q : Ideal R | Q.IsPrime ∧ Ideal.span {y} ≤ Q ∧ Q ≤ P} J)
    (period : (Ideal.span {y}).minimalPrimes → ℕ)
    (cycle : ∀ c : (Ideal.span {y}).minimalPrimes, c.val ≤ P →
      ∃ sheet : (Fin D.rank → ℤ) ⧸ D.L, period c = Function.minimalPeriod
        (Equiv.addLeft (D.v : (Fin D.rank → ℤ) ⧸ D.L)) sheet)
    (base : ε * ray.length < 1 → Associated (f y) patch.extracted)
    (eqn : ∀ h, Associated (x (D.label h))
      (cutEquation (P ∈ ⋃ l ∈ {l | MarkedIndex D.s
        ((ε * ray.length : ℚ) : ℝ) (period l)}, {Q : Ideal R | l.val ≤ Q}) y)) :
    Nonempty (PrimeRayCenter f ι d m ε x factor) := by
  have huniq (h : ε * ray.length < 1) :
      ∃! c : (Ideal.span {y}).minimalPrimes, c.val ≤ P := by
    obtain ⟨J, hJ⟩ := least h
    exact branch_existsUnique (hJ.1.2.1.trans hJ.1.2.2) hJ
  choose component hc using fun h => (huniq h).exists
  refine ⟨primeCenterOfBranch f x factor j z hz parameter patch center D hf P
    (fun c : (Ideal.span {y}).minimalPrimes => {Q : Ideal R | c.val ≤ Q}) period
    component hc ?_ (fun h => cycle (component h) (hc h)) y base eqn⟩
  exact fun h l hl => (huniq h).unique hl (hc h)

end Q473Plus.Volume.Cartier
