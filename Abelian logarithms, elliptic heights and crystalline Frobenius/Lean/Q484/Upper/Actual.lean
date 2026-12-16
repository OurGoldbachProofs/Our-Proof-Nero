import Q484.Upper.Dual
import Q484.Upper.Event
import Q484.Upper.Count

namespace Q484.Upper
open Q484.Main Q484.Stopping Finset
open scoped Classical

def FrequencyBudget {V : Type*} [AddCommGroup V] (S W : AddSubgroup V) (D : ℕ) : Prop :=
  D ≤ (S ⊔ W).index ∧
  D * Nat.card W ≤ S.index * Nat.card ↥(S ⊓ W) ∧
  (S ⊓ W).relIndex W * D ≤ S.index

variable {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ) (pool : Finset ℕ)
    [∀ p : ↥pool, Fact p.val.Prime] {N q : ℕ} [NeZero N]
    (hqN : q ∣ N) (hd : ∀ l : ↥pool, l.val ∣ N) (F : Set (κ → ℤ))
    {G : Type} [Group G]
    (B : ∀ p : ↥pool, Submodule (ZMod p.val) (κ → ZMod p.val))
    (h : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val F) (B p))
    (σ : G →* CoordinateAut κ N) (r : ℕ)
    (z : ∀ p : ↥pool, B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)
    (y : ℕ)

/-- Only the global action is input. Its reductions give the local events. -/
theorem actual_event_budget (hr : 0 < r) (hy : 0 < y) (hp : ∀ p ∈ pool, y ≤ p)
    (g : G)
    (he : complementEvent (fun p : ↥pool => reducedEquationLattice p.val F) B h
      (fun p => reduceRepresentation (hd p) σ) r g z) :
    g ≠ 1 ∧ FrequencyBudget
      ((samplingSubgroup e pool hqN hd (fun p => pulledGraph (h p) (z p))).map
        (σ g).toAddEquiv.toAddMonoidHom)
      ((integralSolutions F).toAddSubgroup.map (reduceIntegral N)) (y ^ r) := by
  constructor
  · intro hg
    subst g
    exact complementEvent_not_one _ B h (fun p => reduceRepresentation (hd p) σ) hr z he
  · exact (actual_event_frequency_test e pool hqN hd F B h
      (fun p => reduceRepresentation (hd p) σ) r g z (σ g).toAddEquiv
      (representation_residue hd σ g) y hy hp).1 he

/-- Apply a counting estimate for arbitrary sets of admissible conjugates.
The counting hypothesis mentions only the subgroup tests. -/
theorem actual_event_upper [Fintype G] (hr : 0 < r) (hy : 0 < y)
    (hp : ∀ p ∈ pool, y ≤ p) (δ degree A : ℝ)
    (hdeg : degree = A * (Fintype.card G : ℝ))
    (hcount : ∀ s : Finset G, (∀ g ∈ s, g ≠ 1 ∧ FrequencyBudget
      ((samplingSubgroup e pool hqN hd (fun p => pulledGraph (h p) (z p))).map
        (σ g).toAddEquiv.toAddMonoidHom)
      ((integralSolutions F).toAddSubgroup.map (reduceIntegral N)) (y ^ r)) →
        (s.card : ℝ) < δ * degree) :
    ((univ.filter (fun g : G => complementEvent
      (fun p : ↥pool => reducedEquationLattice p.val F) B h
      (fun p => reduceRepresentation (hd p) σ) r g z)).card : ℝ) /
        (univ : Finset G).card < A * δ := by
  rw [card_univ, div_lt_iff₀ (by positivity : 0 < (Fintype.card G : ℝ))]
  refine lt_of_lt_of_eq (hcount _ ?_) ?_
  · intro g hg
    exact actual_event_budget e pool hqN hd F B h σ r z y hr hy hp g (mem_filter.mp hg).2
  · rw [hdeg]
    ring

end Q484.Upper
