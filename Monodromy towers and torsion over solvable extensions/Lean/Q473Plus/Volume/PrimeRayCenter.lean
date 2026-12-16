import Q473Plus.Volume.PrimeRayData

namespace Q473Plus.Volume.Cartier
open scoped Classical

variable {R S ι : Type} [CommRing R] [CommRing S] [Algebra ℂ S] [IsLocalRing S]
    {d m : ℕ} {ε : ℚ}

structure PrimeRayCenter (f : R →+* S) (ι : Type) (d m : ℕ) (ε : ℚ)
    (x : ι → R) (factor : S) where
  basis : Module.Basis (Fin d) S (KaehlerDifferential ℂ S)
  z : Fin d → S
  dz : ∀ i, KaehlerDifferential.D ℂ S (z i) = basis i
  j : Fin d
  parameter : IsLocalRing.maximalIdeal S = Ideal.span {z j}
  ray : Ray
  patch : ToricPatch ray m ε S
  center : patch.z patch.a = z j
  branch : BranchData ray ε ι
  equation : ∀ h, Associated (f (x (branch.label h)))
    (if branch.selected then patch.extracted else 1)
  contribution : Associated factor patch.multiplier

noncomputable def PrimeRayCenter.sectionData {f : R →+* S} {x : ι → R} {factor : S}
    (E : PrimeRayCenter f ι d m ε x factor) (a : R) (ha : ∀ i, x i ^ m ∣ a) :
    PrimeRayData S ι d m ε (factor * f a) where
  basis := E.basis
  z := E.z
  dz := E.dz
  j := E.j
  parameter := E.parameter
  ray := E.ray
  patch := E.patch
  center := E.center
  branch := E.branch
  x := fun i => f (x i)
  equation := E.equation
  a := Classical.choose E.contribution.symm.dvd * f a
  value := by
    have h := Classical.choose_spec E.contribution.symm.dvd
    exact (congrArg (fun b => b * f a) h).trans (mul_assoc _ _ _)
  vanish i := by
    apply dvd_mul_of_dvd_right
    simpa only [map_pow] using map_dvd f (ha i)

end Q473Plus.Volume.Cartier
