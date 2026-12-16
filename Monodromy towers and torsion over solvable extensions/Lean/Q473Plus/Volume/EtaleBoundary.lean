import Q473Plus.Volume.EtaleParameters
import Q473Plus.Volume.HeightOneCanonical
import Q473Plus.Volume.ToricAtlas

namespace Q473Plus.Volume.Cartier
open scoped Classical

variable {d : ℕ} {S : Type} [CommRing S] [Algebra ℂ S] [IsLocalRing S]
    [Algebra (MvPolynomial (Fin d) ℂ) S] [IsScalarTower ℂ (MvPolynomial (Fin d) ℂ) S]
    [Algebra.FormallyEtale (MvPolynomial (Fin d) ℂ) S]

noncomputable def BoundaryPrimeChart.ofEtale {m : ℕ} {ray : Ray} {ε : ℚ}
    (hε : 0 ≤ ε) (w : Fin d → Fin d → ℕ) (u : Fin d → Sˣ)
    (z : Fin d → S) (hz : ∀ i, z i = algebraMap (MvPolynomial (Fin d) ℂ) S (MvPolynomial.X i))
    (s : Finset (Fin d))
    (j : Fin d) (parameter : IsLocalRing.maximalIdeal S = Ideal.span {z j})
    (C : ToricPatch ray m ε S) (center : C.z C.a = z j)
    {ι : Type} (D : BranchData ray ε ι) (x : ι → S)
    (eqn : ∀ h, Associated (x (D.label h)) (if D.selected then C.extracted else 1))
    (a : S) (vanish : ∀ i, x i ^ m ∣ a) :
    BoundaryPrimeChart S m
      ((∏ i ∈ s, toricCoordinates w z (fun k => ↑(u k)) i) ^ m)
      ((etaleParameterBasis d S).det (fun i => KaehlerDifferential.D ℂ S
        (toricCoordinates w z (fun k => ↑(u k)) i)) ^ m * (C.multiplier * a)) where
  d := d
  B := etaleParameterBasis d S
  w := w
  z := z
  u := u
  coordinates i := by rw [hz i]; exact etaleParameterBasis_eq d S i
  boundary := s
  j := j
  parameter := parameter
  fixed := C.multiplier
  sectionValue := a
  denominator := rfl
  numerator := rfl
  ray := ray
  ε := ε
  hε := hε
  chart := center ▸ C.chart
  marked := by
    intro hm
    have H := (ray.marked_iff_sheet ε D.s D.L D.v 0 D.he D.hf D.ho).mp hm
    have hs : D.selected := H.2
    have heq := eqn H.1
    rw [if_pos hs] at heq
    refine ⟨x (D.label H.1), ?_, vanish _⟩
    rw [← center]
    exact C.divides_extracted.trans heq.symm.dvd

end Q473Plus.Volume.Cartier
