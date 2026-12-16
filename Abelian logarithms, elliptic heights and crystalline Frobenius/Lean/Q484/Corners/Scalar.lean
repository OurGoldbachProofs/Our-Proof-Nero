import Q484.Corners.Permutation
noncomputable section
namespace Q484.Corners

variable {ι I : Type*} [DecidableEq ι] {N : ℕ} [NeZero N]
  (S : Finset (Finset ι)) (P : (↥S → ZMod N) → Prop)

def scalarWeights (χ : I → ZMod N → ℕ → ℂ) (r : I → ι → ZMod N) :
    Subtype P × I → ℕ → ℂ :=
  fun i => χ i.2 (∑ c : ↥S, (∏ j ∈ c.val, r i.2 j) * i.1.val c)

theorem scalar_localize (hp : maximalCondition S P)
    (hS : ∀ c ∈ S, ∀ q ⊆ c, q ∈ S) (ρ Δ : I → ι → ZMod N)
    (χ : I → ZMod N → ℕ → ℂ) :
    scalarWeights S P χ (ρ + Δ) =
      scalarWeights S P χ Δ ∘ labelPerm (fun i => finitePerm S (ρ i) P hp hS) := by
  funext i
  exact congrArg (χ i.2) (finiteDown_eval S (ρ i.2) (Δ i.2) hS i.1.val)

end Q484.Corners
