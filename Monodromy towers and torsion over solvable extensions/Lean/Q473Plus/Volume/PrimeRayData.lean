import Q473Plus.Volume.LocalizedBoundary
import Q473Plus.Volume.PulledNonzero

namespace Q473Plus.Volume.Cartier

open scoped Classical

structure PrimeRayData (S : Type) [CommRing S] [Algebra ℂ S] [IsLocalRing S]
    (ι : Type) (d m : ℕ) (ε : ℚ) (v : S) where
  basis : Module.Basis (Fin d) S (KaehlerDifferential ℂ S)
  z : Fin d → S
  dz : ∀ i, KaehlerDifferential.D ℂ S (z i) = basis i
  j : Fin d
  parameter : IsLocalRing.maximalIdeal S = Ideal.span {z j}
  ray : Ray
  patch : ToricPatch ray m ε S
  center : patch.z patch.a = z j
  branch : BranchData ray ε ι
  x : ι → S
  equation : ∀ h, Associated (x (branch.label h))
    (if branch.selected then patch.extracted else 1)
  a : S
  value : v = patch.multiplier * a
  vanish : ∀ i, x i ^ m ∣ a

theorem prime_ray_boundary {R K L ι : Type} [CommRing R] [IsDomain R]
    [Algebra ℂ R] [Field K] [Field L] [Algebra ℂ K] [Algebra K L] [Algebra R L]
    {d m : ℕ} {ε : ℚ} (hε : 0 ≤ ε)
    (B : Module.Basis (Fin d) R (KaehlerDifferential ℂ R)) (y : Fin d → R)
    (C : Module.Basis (Fin d) K (KaehlerDifferential ℂ K)) (x : Fin d → K)
    (hx : ∀ i, KaehlerDifferential.D ℂ K (x i) = C i)
    (xy : ∀ i, algebraMap R L (y i) = algebraMap K L (x i))
    (s : Finset (Fin d)) (v : R) (P : Ideal R) [P.IsPrime]
    {S : Type} [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra R S]
    (tower : IsScalarTower ℂ R S) [IsLocalization P.primeCompl S]
    [IsLocalRing S] [IsNoetherianRing S]
    (E : PrimeRayData S ι d m ε
      (algebraMap R S v)) :
    Nonempty (BoundaryPrimeChart S m
      (algebraMap R S ((∏ i ∈ s, y i) ^ m))
      (algebraMap R S
        (B.det (fun i => KaehlerDifferential.D ℂ R (y i)) ^ m * v))) := by
  letI := tower
  letI : Algebra.FormallyEtale R S :=
    Algebra.FormallyEtale.of_isLocalization P.primeCompl
  have hi : Function.Injective (algebraMap R S) :=
    IsLocalization.injective S P.primeCompl_le_nonZeroDivisors
  exact localized_boundary_chart hε B y E.basis E.z E.dz
    (pulled_coordinates_ne_zero hi C x hx y xy) s E.j E.parameter E.patch
    E.center E.branch E.x E.equation v E.a E.value E.vanish

end Q473Plus.Volume.Cartier
