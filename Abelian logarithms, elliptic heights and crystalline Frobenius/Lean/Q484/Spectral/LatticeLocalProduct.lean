import Q484.Spectral.LatticeLocalChecks
import Q484.Spectral.LatticeSampleSplit
import Q484.Spectral.LatticeProductOrder

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R n m : ℕ} {A : Type} [Fintype A] {P : A → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
  (e : Fin m ≃ (Fin r → Fin R) × Fin (R^3))
  (E Z G : CellArray c ℝ)
  (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))

include split in
set_option maxHeartbeats 1200000 in
theorem latticeLocalProduct (s : Finset (Fin m)) (w : latticeDraw c seq)
    (f : latticeEdgeAssignment P) (input : latticeInputs (chamberPorts P c)) :
    let i := (input, latticeEdgeWords P c (latticeCellPerm c seq w) f)
    (∏ j, latticeLocalValue c seq e (fun x y => (E x y : ℂ)) s w f j) =
      ((∏ j ∈ s, (latticeSample (K := ℝ) c e E i j : ℂ)) *
        ∏ j ∈ sᶜ, ((latticeSample (K := ℝ) c e Z i j : ℂ) + (latticeSample (K := ℝ) c e G i j : ℂ))) *
      latticeIndependentChecks (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
        i.2.1 i.2.2 := by
  intro i
  rw [latticeProductOrder e seq]
  apply congrArg₂ (· * ·)
  · refine Eq.trans ?_ (latticeSample_prod c e E Z G split i s)
    refine Finset.prod_congr rfl fun j _ => ?_
    exact latticeLocalValue_cell c seq e (fun x y => (E x y : ℂ)) s w f j input
  · exact latticeLocalValue_checks c seq e (fun x y => (E x y : ℂ)) s w f

end
end Q484.Spectral
