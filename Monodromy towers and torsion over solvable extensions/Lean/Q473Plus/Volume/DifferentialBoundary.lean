import Q473Plus.Volume.EtaleParameters
import Q473Plus.Volume.HeightOneCanonical
import Q473Plus.Volume.ToricAtlas

namespace Q473Plus.Volume.Cartier
open scoped Classical

variable {d : ℕ} {S : Type} [CommRing S] [Algebra ℂ S] [IsLocalRing S]


noncomputable def BoundaryPrimeChart.ofDifferentialBasis {m : ℕ} {ray : Ray} {ε : ℚ}
    (hε : 0 ≤ ε) (w : Fin d → Fin d → ℕ) (u : Fin d → Sˣ)
    (B : Module.Basis (Fin d) S (KaehlerDifferential ℂ S))
    (z : Fin d → S) (hz : ∀ i, KaehlerDifferential.D ℂ S (z i) = B i)
    (s : Finset (Fin d))
    (j : Fin d) (parameter : IsLocalRing.maximalIdeal S = Ideal.span {z j})
    (C : ToricPatch ray m ε S) (center : C.z C.a = z j)
    {ι : Type} (D : BranchData ray ε ι) (x : ι → S)
    (eqn : ∀ h, Associated (x (D.label h)) (if D.selected then C.extracted else 1))
    (a : S) (vanish : ∀ i, x i ^ m ∣ a) :
    BoundaryPrimeChart S m
      ((∏ i ∈ s, toricCoordinates w z (fun k => ↑(u k)) i) ^ m)
      (B.det (fun i => KaehlerDifferential.D ℂ S
        (toricCoordinates w z (fun k => ↑(u k)) i)) ^ m * (C.multiplier * a)) where
  d := d
  B := B
  w := w
  z := z
  u := u
  coordinates := hz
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
