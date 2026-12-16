import Q473Plus.Volume.DifferentialBoundary
import Q473Plus.Volume.LocalTopChange
import Q473Plus.Volume.DvrCoordinates

namespace Q473Plus.Volume.Cartier
open scoped Classical

variable {d : ℕ} {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    [Algebra R S] [IsScalarTower ℂ R S] [Algebra.FormallyEtale R S]

theorem localized_boundary_chart [IsDomain S] [IsLocalRing S] [IsNoetherianRing S] {m : ℕ} {ray : Ray} {ε : ℚ}
    (hε : 0 ≤ ε)
    (B : Module.Basis (Fin d) R (KaehlerDifferential ℂ R)) (y : Fin d → R)
    (B' : Module.Basis (Fin d) S (KaehlerDifferential ℂ S)) (z : Fin d → S)
    (hz : ∀ i, KaehlerDifferential.D ℂ S (z i) = B' i)
    (hne : ∀ i, algebraMap R S (y i) ≠ 0)
    (s : Finset (Fin d))
    (j : Fin d)
    (parameter : IsLocalRing.maximalIdeal S = Ideal.span {z j})
    (C : ToricPatch ray m ε S) (center : C.z C.a = z j)
    {ι : Type} (D : BranchData ray ε ι) (x : ι → S)
    (eqn : ∀ h, Associated (x (D.label h)) (if D.selected then C.extracted else 1))
    (v : R) (a : S) (hv : algebraMap R S v = C.multiplier * a)
    (vanish : ∀ i, x i ^ m ∣ a) :
    Nonempty (BoundaryPrimeChart S m (algebraMap R S ((∏ i ∈ s, y i) ^ m))
      (algebraMap R S (B.det (fun i => KaehlerDifferential.D ℂ R (y i)) ^ m * v))) := by
  obtain ⟨w, u, hy⟩ := dvr_toric_coordinates z
    (fun i => algebraMap R S (y i)) j parameter hne
  let factor := (localBasisAtGenericPoint S B).det B' ^ m
  have he := BoundaryPrimeChart.ofDifferentialBasis hε w u B' z hz s j parameter C center D x
    eqn (factor * a) (fun i => dvd_mul_of_dvd_right (vanish i) _)
  rw [← hy] at he
  rw [map_pow, map_prod, map_mul, map_pow, local_top_at_generic_point, hv]
  have hd (f : Fin d → KaehlerDifferential ℂ S) :
      (localBasisAtGenericPoint S B).det f =
        (localBasisAtGenericPoint S B).det B' * B'.det f := by
    simp only [Module.Basis.det_apply, ← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix]
  rw [hd, mul_pow]
  have hmul (b : S) : factor * b * (C.multiplier * a) =
      b * (C.multiplier * (factor * a)) := by ring
  rw [hmul]
  exact ⟨he⟩

end Q473Plus.Volume.Cartier
