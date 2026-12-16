import Q473Plus.Volume.PrimeRayCenter
import Q473Plus.Volume.BranchCenter
import Q473Plus.Volume.EtaleParameters

namespace Q473Plus.Volume.Cartier

open scoped Classical

variable {R S ι : Type} [CommRing R] [CommRing S] [Algebra ℂ S] [IsLocalRing S]
    {d m : ℕ} {ε : ℚ} [Algebra (MvPolynomial (Fin d) ℂ) S]
    [IsScalarTower ℂ (MvPolynomial (Fin d) ℂ) S]
    [Algebra.FormallyEtale (MvPolynomial (Fin d) ℂ) S]

noncomputable def primeCenterOfBranch {ray : Ray} (f : R →+* S) (x : ι → R)
    (factor : S) (j : Fin d)
    (z : Fin d → S) (hz : ∀ i, z i = algebraMap (MvPolynomial (Fin d) ℂ) S (MvPolynomial.X i))
    (parameter : IsLocalRing.maximalIdeal S = Ideal.span {z j})
    (patch : ToricPatch ray m ε S) (center : patch.z patch.a = z j)
    (D : BranchData ray ε ι)
    (hf : Associated factor patch.multiplier)
    {X K : Type} (point : X) (supp : K → Set X) (period : K → ℕ)
    (component : ε * ray.length < 1 → K)
    (hx : ∀ h, point ∈ supp (component h))
    (unique : ∀ h l, point ∈ supp l → l = component h)
    (cycle : ∀ h, ∃ sheet : (Fin D.rank → ℤ) ⧸ D.L,
      period (component h) = Function.minimalPeriod
        (Equiv.addLeft (D.v : (Fin D.rank → ℤ) ⧸ D.L)) sheet)
    (y : R)
    (base : ε * ray.length < 1 → Associated (f y) patch.extracted)
    (eqn : ∀ h, Associated (x (D.label h))
      (cutEquation (point ∈ ⋃ l ∈ {l | MarkedIndex D.s
        ((ε * ray.length : ℚ) : ℝ) (period l)}, supp l) y)) :
    PrimeRayCenter f ι d m ε x factor where
  basis := etaleParameterBasis d S
  z := z
  dz i := by rw [hz i]; exact etaleParameterBasis_eq d S i
  j := j
  parameter := parameter
  ray := ray
  patch := patch
  center := center
  branch := D
  contribution := hf
  equation := by
    intro h
    obtain ⟨sheet, hs⟩ := cycle h
    exact ((eqn h).map f).trans (branch_center_equation patch D f y _ point supp period
      (component h) (hx h) (unique h) sheet hs Iff.rfl (base h))

end Q473Plus.Volume.Cartier
