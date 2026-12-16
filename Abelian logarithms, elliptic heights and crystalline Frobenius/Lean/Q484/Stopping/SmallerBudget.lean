import Q484.Stopping.RationalIndex
import Q484.Upper.Actual

namespace Q484.Stopping
open Q484.Main Q484.Upper Module
open scoped Classical

theorem rational_smaller_budget {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : κ) (pool : Finset ℕ)
    [∀ p : ↥pool, Fact p.val.Prime] {N q : ℕ} [NeZero N]
    (hqN : q ∣ N) (hd : ∀ l : ↥pool, l.val ∣ N) (F : Set (κ → ℤ))
    {G : Type} [Group G]
    (B : ∀ p : ↥pool, Submodule (ZMod p.val) (κ → ZMod p.val))
    (h : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val F) (B p))
    (σ : G →* CoordinateAut κ N) (g : G)
    (z : ∀ p : ↥pool, B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)
    (U : Submodule ℚ (κ → ℚ)) (hu : finrank ℚ U < finrank ℚ (equationSpace ℚ F))
    (D : ℕ) (hD : D ≤ ∏ l ∈ pool, l) :
    FrequencyBudget ((samplingSubgroup e pool hqN hd (fun p => pulledGraph (h p) (z p))).map
      (σ g).toAddEquiv.toAddMonoidHom)
      ((rationalLattice U).toAddSubgroup.map (reduceIntegral N)) D := by
  have hi := rational_smaller_index e pool hqN hd F B h
    (fun p => reduceRepresentation (hd p) σ) g z (σ g).toAddEquiv
    (representation_residue hd σ g) U hu D hD
  exact (event_frequency_test _ _ (E := True) (D := D) (fun _ => hi)).1 trivial

end Q484.Stopping
