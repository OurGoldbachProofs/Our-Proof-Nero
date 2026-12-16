import Q484.OneEquation.GaloisWitness
import Q484.Stopping.PulledGraph

namespace Q484.OneEquation
open Q484.Main Q484.Stopping Q484.General Q484.Scales
open Filter
open scoped Classical

theorem graph_samples {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {h : κ → ℂ} {F : Set (κ → ℤ)} {P : Finset ℕ}
    [∀ l : ↥P, Fact l.val.Prime] {p k n q : ℕ}
    (cond : ConditionedAt e h F P p k n q) :
    let m := sampledIndex F P q
    let N := m^k
    let W := fun l : ↥P => reducedEquationLattice l.val F
    ∀ (hq : q ∣ N) (hd : ∀ l : ↥P, l.val ∣ N)
      (B : ∀ l : ↥P, Submodule (ZMod l.val) (κ → ZMod l.val))
      (compl : ∀ l, IsCompl (W l) (B l))
      (z : ∀ l, B l →ₗ[ZMod l.val] W l),
      let S := samplingSubgroup e P hq hd (fun l => pulledGraph (compl l) (z l))
      S.index = m ∧ ¬ p ∣ m ∧
        ∀ [NeZero N] [Fintype S], sampledBounds h m k N S := by
  intro m N W hq hd B compl z
  obtain ⟨_,_,_,_,_,_,_,_,hc⟩ := cond
  exact hc _ (fun l => pulledGraph_complement (compl l) (z l))

#print axioms graph_samples
end Q484.OneEquation
