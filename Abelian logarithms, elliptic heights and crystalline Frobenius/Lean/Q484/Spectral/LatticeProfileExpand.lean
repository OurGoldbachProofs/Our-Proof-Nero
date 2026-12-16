import Q484.Spectral.LatticeProfileTensor

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R n N : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
  (e : Fin (R*N) ≃ (Fin r → Fin R) × Fin (R^3))
  (E Z G : CellArray c ℝ) (l u : ℝ) (w : latticeDraw c seq)

def latticeCellAt (V : CellArray c ℝ) (i : latticeFillings (chamberPorts P c))
    (o : Fin r → Fin R) (k : Fin (R^3)) : ℝ :=
  V (fun a j => i.2.2 a k (cellCheck (Finset.mem_erase.mp j.property).2 o) j)
    (fun a => i.2.1 a k (cellCheck (c.mem a) o))

def latticeProfileCell (p : GridProfile r R l u) (i : latticeFillings (chamberPorts P c))
    (o : Fin r → Fin R) : ℂ :=
  ∑ t ∈ sweepLocalWords (Fin (R^3)) (p.val o), ∏ k : Fin (R^3),
    ((if t k = 1 then latticeCellAt c E i o k else
      if t k = 2 then latticeCellAt c G i o k else latticeCellAt c Z i o k : ℝ) : ℂ)

theorem latticeProfileCell_eq (p : GridProfile r R l u)
    (i : latticeFillings (chamberPorts P c)) (o : Fin r → Fin R) :
    ((∑ t ∈ sweepLocalWords (Fin (R^3)) (p.val o),
      sweepLocalTerm e (latticeSample (K := ℝ) c e E i) (latticeSample (K := ℝ) c e Z i)
        (latticeSample (K := ℝ) c e G i) o t : ℝ) : ℂ) = latticeProfileCell c E Z G l u p i o := by
  simp only [latticeProfileCell, sweepLocalTerm, Complex.ofReal_sum, Complex.ofReal_prod,
    latticeSample, Equiv.apply_symm_apply, latticeCellAt]

set_option maxHeartbeats 1200000 in
theorem latticeProfileExpand (p : GridProfile r R l u)
    (x : latticeOutputs (chamberPorts P c)) (y : latticeInputs (chamberPorts P c)) :
    latticeProfileTensor c seq e E Z G l u w p x y =
      ∑ i : latticeFillings (chamberPorts P c),
        (latticeSignedCoeff (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
          (latticeSignBits c seq w) x y i : ℂ) *
          ∏ o, latticeProfileCell c E Z G l u p i o := by
  unfold latticeProfileTensor sweepPatternEntry
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_prod]
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun o _ => ?_)
  exact latticeProfileCell_eq c e E Z G l u p i o

end
end Q484.Spectral

