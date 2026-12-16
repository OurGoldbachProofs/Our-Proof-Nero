import Q484.Stopping.ActualIndex
import Q484.Stopping.SmallerIndex

namespace Q484.Stopping
open Q484.Main
open scoped Classical
variable {κ : Type} [Fintype κ] (e : κ) (pool : Finset ℕ)
    [∀ p : ↥pool, Fact p.val.Prime] {N q : ℕ}
    (hqN : q ∣ N) (hd : ∀ l : ↥pool, l.val ∣ N) (F : Set (κ → ℤ))

/-- L1257–1260. A subgroup generated inside a d-generator group costs
at most d dimensions at each prime in the pool. -/
theorem actual_smaller_index [NeZero N] {G : Type} [Group G]
    (B : ∀ p : ↥pool, Submodule (ZMod p.val) (κ → ZMod p.val))
    (h : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val F) (B p))
    (ρ : ∀ p : ↥pool, G →* ((κ → ZMod p.val) ≃ₗ[ZMod p.val] (κ → ZMod p.val)))
    (g : G) (z : ∀ p : ↥pool, B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)
    (γ : (κ → ZMod N) ≃+ (κ → ZMod N))
    (hγ : ∀ p v, residueMap κ (hd p) (γ v) = ρ p g (residueMap κ (hd p) v))
    (d : ℕ) (x : Fin d → κ → ZMod N) (T : AddSubgroup (κ → ZMod N))
    (hT : T ≤ AddSubgroup.closure (Set.range x)) :
    (∏ l ∈ pool, l) ^ (Module.finrank ℤ (integralSolutions F) - d) ≤
      ((samplingSubgroup e pool hqN hd (fun p => pulledGraph (h p) (z p))).map
        γ.toAddMonoidHom ⊔ T).index := by
  let u := fun (p : ↥pool) (i : Fin d) => residueMap κ (hd p) (x i)
  let W' := fun p : ↥pool => Submodule.span (ZMod p.val) (Set.range (u p))
  refine smaller_index pool _ B h ρ g z _ T (fun p => residueMap κ (hd p))
    (fun p => residueMap_surjective κ (hd p)) ?_ W' ?_ _ d
    (fun p => reductionRank p.val F (integralSolutions F) (integralSolutions_iff F)) ?_
  · intro p v hv
    obtain ⟨a,ha,rfl⟩ := hv
    exact ⟨_,(samplingSubgroup_mem e pool hqN hd _ a).mp ha |>.2 p,(hγ p a).symm⟩
  · intro p v hv
    have hi : AddSubgroup.closure (Set.range x) ≤
        (W' p).toAddSubgroup.comap (residueMap κ (hd p)) := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨i,rfl⟩
      change u p i ∈ Submodule.span (ZMod p.val) (Set.range (u p))
      exact Submodule.subset_span (Set.mem_range_self i)
    exact hi (hT hv)
  · intro p
    unfold W'
    rw [← Fintype.range_linearCombination (ZMod p.val) (u p)]
    simpa using LinearMap.finrank_range_le (Fintype.linearCombination (ZMod p.val) (u p))

end Q484.Stopping
