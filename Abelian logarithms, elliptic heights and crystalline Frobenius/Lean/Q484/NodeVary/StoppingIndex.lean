import Q484.Stopping.SmallerBudget
import Q484.Main.SelectedSequence

namespace Q484.NodeVary
open Q484.Main Q484.Stopping Q484.Upper Q484.Readout Module
open scoped Classical

private theorem zero_graph_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W B : Submodule K V} (h : IsCompl W B) : pulledGraph h 0 = B := by
  ext x
  change splitCoordinates h x ∈ LinearMap.ker (graphProjection (0 : B →ₗ[K] W)) ↔ x ∈ B
  rw [graph_mem, LinearMap.zero_apply]
  constructor
  · intro hx
    have he := (splitCoordinates h).symm_apply_apply x
    change (splitCoordinates h x).1.val + (splitCoordinates h x).2.val = x at he
    rw [hx, Submodule.coe_zero, zero_add] at he
    exact he ▸ (splitCoordinates h x).2.property
  · intro hx
    have he := (splitCoordinates h).apply_symm_apply ((0 : W), (⟨x,hx⟩ : B))
    change splitCoordinates h ((0 : V) + x) = _ at he
    rw [zero_add] at he
    exact congrArg Prod.fst he

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- §4.2, lines 1257–1261. The same complement works for every
coordinate automorphism and every smaller rational subspace. -/
theorem sampling_smaller_index (e : κ) (pool : Finset ℕ)
    [∀ l : ↥pool, Fact l.val.Prime] {N q : ℕ} [NeZero N]
    (hqN : q ∣ N) (hd : ∀ l : ↥pool, l.val ∣ N) (F : Set (κ → ℤ))
    (B : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (h : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val F) (B l))
    (γ : CoordinateAut κ N)
    (U : Submodule ℚ (κ → ℚ)) (hu : finrank ℚ U < finrank ℚ (equationSpace ℚ F))
    (D : ℕ) (hD : D ≤ ∏ l ∈ pool, l) :
    D ≤ ((samplingSubgroup e pool hqN hd B).map γ.toAddEquiv.toAddMonoidHom ⊔
      (rationalLattice U).toAddSubgroup.map (reduceIntegral N)).index := by
  let σ := MonoidHom.id (CoordinateAut κ N)
  have hi := rational_smaller_index e pool hqN hd F B h
    (fun l => reduceRepresentation (hd l) σ) γ (fun _ => 0)
    (σ γ).toAddEquiv (representation_residue hd σ γ) U hu D hD
  have he : (fun l => pulledGraph (h l) 0) = B := funext fun l => zero_graph_eq (h l)
  rw [he] at hi
  exact hi

/-- Apply to the sampling field of DenseSelectedAt. -/
theorem conditioned_smaller_index {e : κ} {x : κ → ℂ} {F : Set (κ → ℤ)}
    {pool : Finset ℕ} [∀ l : ↥pool, Fact l.val.Prime] {p k n q : ℕ}
    (hs : ConditionedAt e x F pool p k n q)
    (B : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (h : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val F) (B l))
    (D : ℕ) (hD : D ≤ ∏ l ∈ pool, l) :
    let m := sampledIndex F pool q
    let N := m ^ k
    ∃ S : AddSubgroup (κ → ZMod N), S.index = m ∧
      (∀ [NeZero N] [Fintype S], sampledBounds x m k N S) ∧
      ∀ (γ : CoordinateAut κ N) (U : Submodule ℚ (κ → ℚ)),
        finrank ℚ U < finrank ℚ (equationSpace ℚ F) →
        D ≤ (S.map γ.toAddEquiv.toAddMonoidHom ⊔
          (rationalLattice U).toAddSubgroup.map (reduceIntegral N)).index := by
  intro m N
  obtain ⟨_, _, _, _, _, hN, hqN, hd, hc⟩ := hs
  letI : NeZero N := ⟨hN.ne'⟩
  refine ⟨samplingSubgroup e pool hqN hd B, (hc B h).1, (hc B h).2.2, ?_⟩
  intro γ U hu
  exact sampling_smaller_index e pool hqN hd F B h γ U hu D hD

end Q484.NodeVary
