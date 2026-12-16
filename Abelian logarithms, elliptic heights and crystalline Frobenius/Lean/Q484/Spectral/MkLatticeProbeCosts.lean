import Q484.Spectral.LatticeProbeCosts
import Q484.Tensor.ProbeTravel

namespace Q484.Spectral
open Real Finset Q484.Tensor
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (E Z G : CellArray c ℝ)
  (l u : ℝ) (Q : (Fin r → Fin R) → OrdinarySystem (Fin r))
  (t : (Fin r → Fin R) → ℝ) (M W A L : ℝ)

def LatticeProfileCostAt (p : GridProfile r R l u) : Prop :=
  (∑ o, sweepCellValue p Q (latticeSiteAlphabet P)
    (latticeCellFamily c E Z G) t o / R) ≤ gridAllowance r R (M+3*W) (A-M) L l u 0 0 p

def LatticeProfileCosts : Prop :=
  ∀ p : GridProfile r R l u, LatticeProfileCostAt c E Z G l u Q t M W A L p

private def canonicalAlphabet (P : J → FixedPorts r R) :
    ∀ i, Fintype (latticeSiteAlphabet P i) := fun i => inferInstance

set_option maxHeartbeats 1600000 in
theorem mkLatticeProfileCostAt (p : GridProfile r R l u)
    (f : ∀ i, Fintype (latticeSiteAlphabet P i))
    (h : letI := f
         (∑ o, sweepCellValue p Q (latticeSiteAlphabet P)
           (latticeCellFamily c E Z G) t o / R) ≤ gridAllowance r R (M+3*W) (A-M) L l u 0 0 p) :
    LatticeProfileCostAt c E Z G l u Q t M W A L p := by
  have e : f = canonicalAlphabet P := Subsingleton.elim _ _
  subst f
  exact h

theorem mkLatticeProfileCosts (f : ∀ i, Fintype (latticeSiteAlphabet P i))
    (h : letI := f
         ∀ p : GridProfile r R l u,
          (∑ o, sweepCellValue p Q (latticeSiteAlphabet P)
           (latticeCellFamily c E Z G) t o / R) ≤ gridAllowance r R (M+3*W) (A-M) L l u 0 0 p) :
    LatticeProfileCosts c E Z G l u Q t M W A L :=
  fun p => mkLatticeProfileCostAt c E Z G l u Q t M W A L p f (h p)

theorem mkLatticeProbeCosts
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)
    (M W A L T : ℝ)
    (admissible : OrdinarySystem ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → ℝ → Prop)
    (lift : ∀ K d, admissible K d →
      ∃ (H : OrdinarySystem ↥(latticeLocations P))
        (Q : (Fin r → Fin R) → OrdinarySystem (Fin r))
        (t : (Fin r → Fin R) → ℝ) (a : ℝ), 0 ≤ a ∧ d ∈ Set.Icc (0:ℝ) T ∧
        LatticeProfileCosts c E Z G l u Q t M W A L ∧
        ProbeTravel P x origin hR hδ H a K d Q t) :
    LatticeProbeCosts c E Z G l u x origin hR hδ M W A L T admissible := by
  intro K d hd
  obtain ⟨H,Q,t,a,ha,hd',profiles,travel⟩ := lift K d hd
  exact ⟨H,Q,t,a,ha,hd',profiles,travel⟩

end
end Q484.Spectral

