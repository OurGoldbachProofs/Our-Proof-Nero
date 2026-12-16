import Q484.Stopping.ActualSmaller
import Q484.Stopping.BasisImage

namespace Q484.Stopping
open Q484.Main Module
open scoped Classical
variable {κ : Type} [Fintype κ] (e : κ) (pool : Finset ℕ)
    [∀ p : ↥pool, Fact p.val.Prime] {N q : ℕ}
    (hqN : q ∣ N) (hd : ∀ l : ↥pool, l.val ∣ N) (F : Set (κ → ℤ))

theorem actual_rank_index [NeZero N] {G : Type} [Group G]
    (B : ∀ p : ↥pool, Submodule (ZMod p.val) (κ → ZMod p.val))
    (h : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val F) (B p))
    (ρ : ∀ p : ↥pool, G →* ((κ → ZMod p.val) ≃ₗ[ZMod p.val] (κ → ZMod p.val)))
    (g : G) (z : ∀ p : ↥pool, B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)
    (γ : (κ → ZMod N) ≃+ (κ → ZMod N))
    (hγ : ∀ p v, residueMap κ (hd p) (γ v) = ρ p g (residueMap κ (hd p) v))
    (L : Submodule ℤ (κ → ℤ)) (hL : finrank ℤ L < finrank ℤ (integralSolutions F))
    (D : ℕ) (hD : D ≤ ∏ l ∈ pool, l) :
    D ≤ ((samplingSubgroup e pool hqN hd (fun p => pulledGraph (h p) (z p))).map
      γ.toAddMonoidHom ⊔ L.toAddSubgroup.map (reduceIntegral N)).index := by
  let b := Module.Free.chooseBasis ℤ L
  let a := b.reindex (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm)
  have hi := actual_smaller_index e pool hqN hd F B h ρ g z γ hγ (finrank ℤ L)
    (fun i => reduceIntegral N (a i : κ → ℤ)) _ (basis_image_closure L a N).le
  have hp : 0 < ∏ l ∈ pool, l := Finset.prod_pos fun l hl =>
    (inferInstance : Fact (⟨l,hl⟩ : ↥pool).val.Prime).out.pos
  refine hD.trans (le_trans ?_ hi)
  exact (pow_one (∏ l ∈ pool, l)).symm.le.trans (Nat.pow_le_pow_right hp (by omega))

end Q484.Stopping
