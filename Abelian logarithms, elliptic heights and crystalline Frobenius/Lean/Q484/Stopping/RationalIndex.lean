import Q484.Stopping.RankIndex
import Q484.Stopping.RationalRank

namespace Q484.Stopping
open Q484.Main Module
open scoped Classical
variable {κ : Type} [Fintype κ]

def rationalLattice (U : Submodule ℚ (κ → ℚ)) : Submodule ℤ (κ → ℤ) where
  carrier := {x | (fun i => (x i : ℚ)) ∈ U}
  zero_mem' := by
    change (fun i => ((0 : κ → ℤ) i : ℚ)) ∈ U
    simp only [Pi.zero_apply,Int.cast_zero]
    exact U.zero_mem
  add_mem' := by
    intro x y hx hy
    change (fun i => ((x + y) i : ℚ)) ∈ U
    simp only [Pi.add_apply,Int.cast_add]
    exact U.add_mem hx hy
  smul_mem' := by
    intro c x hx
    change (fun i => ((c • x) i : ℚ)) ∈ U
    simp only [Pi.smul_apply,smul_eq_mul,Int.cast_mul]
    exact U.smul_mem (c : ℚ) hx

theorem rationalLattice_equations (F : Set (κ → ℤ)) :
    rationalLattice (equationSpace ℚ F) = integralSolutions F := by
  ext v
  change (fun i => (v i : ℚ)) ∈ equationSpace ℚ F ↔ _
  simp only [equationSpace_iff, integralForm_int_cast, Int.cast_eq_zero, integralSolutions_iff]

theorem rational_equation_rank (F : Set (κ → ℤ)) :
    finrank ℚ (equationSpace ℚ F) = finrank ℤ (integralSolutions F) := by
  classical
  apply le_antisymm
  · let b := Module.Free.chooseBasis ℤ (integralSolutions F)
    rw [saturatedSpan F _ (integralSolutions_iff F) b, Module.finrank_eq_card_basis b,
      ← Fintype.range_linearCombination]
    simpa using LinearMap.finrank_range_le (Fintype.linearCombination ℚ
      (fun j => fun i => ((b j : κ → ℤ) i : ℚ)))
  · rw [← rationalLattice_equations]
    exact rationalRank _ _ (fun _ hx => hx)

theorem rational_smaller_index (e : κ) (pool : Finset ℕ)
    [∀ p : ↥pool, Fact p.val.Prime] {N q : ℕ} [NeZero N]
    (hqN : q ∣ N) (hd : ∀ l : ↥pool, l.val ∣ N) (F : Set (κ → ℤ))
    {G : Type} [Group G]
    (B : ∀ p : ↥pool, Submodule (ZMod p.val) (κ → ZMod p.val))
    (h : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val F) (B p))
    (ρ : ∀ p : ↥pool, G →* ((κ → ZMod p.val) ≃ₗ[ZMod p.val] (κ → ZMod p.val)))
    (g : G) (z : ∀ p : ↥pool, B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)
    (γ : (κ → ZMod N) ≃+ (κ → ZMod N))
    (hγ : ∀ p v, residueMap κ (hd p) (γ v) = ρ p g (residueMap κ (hd p) v))
    (U : Submodule ℚ (κ → ℚ)) (hu : finrank ℚ U < finrank ℚ (equationSpace ℚ F))
    (D : ℕ) (hD : D ≤ ∏ l ∈ pool, l) :
    D ≤ ((samplingSubgroup e pool hqN hd (fun p => pulledGraph (h p) (z p))).map
      γ.toAddMonoidHom ⊔ (rationalLattice U).toAddSubgroup.map (reduceIntegral N)).index := by
  rw [rational_equation_rank] at hu
  exact actual_rank_index e pool hqN hd F B h ρ g z γ hγ (rationalLattice U)
    (lt_of_le_of_lt (rationalRank _ U (fun _ hx => hx)) hu) D hD

end Q484.Stopping
