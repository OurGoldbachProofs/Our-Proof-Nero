import Q484.Quant.Stage
import Q484.Stopping.ActualIndex

namespace Q484.Quant
open Q484.Stopping Q484.Main Finset
open scoped Classical

theorem event_upper {κ G : Type} [Fintype κ] [Group G] [Fintype G]
    (e : κ) (pool : Finset ℕ) [∀ p : ↥pool, Fact p.val.Prime] {N q : ℕ} [NeZero N]
    (hqN : q ∣ N) (hd : ∀ p : ↥pool, p.val ∣ N) (F : Set (κ → ℤ))
    (B : ∀ p : ↥pool, Submodule (ZMod p.val) (κ → ZMod p.val))
    (h : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val F) (B p))
    (ρ : ∀ p : ↥pool, G →* ((κ → ZMod p.val) ≃ₗ[ZMod p.val] (κ → ZMod p.val)))
    (γ : G → ((κ → ZMod N) ≃+ (κ → ZMod N)))
    (hγ : ∀ g p v, residueMap κ (hd p) (γ g v) = ρ p g (residueMap κ (hd p) v))
    {y β L a V : ℝ} (hy : 0 < y) (hl : 0 < L) (hp : ∀ p ∈ pool, y ≤ (p : ℝ))
    (z : ∀ p : ↥pool, B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)
    (upper : ((univ.filter (fun g : G => stageD β L y ^ L ≤
      (((samplingSubgroup e pool hqN hd (fun p => pulledGraph (h p) (z p))).map
        (γ g).toAddMonoidHom ⊔ (integralSolutions F).toAddSubgroup.map
        (reduceIntegral N)).index : ℝ))).card : ℝ) / (univ : Finset G).card ≤
      V * stageD β L y ^ (-a)) :
    ((univ.filter (fun g => complementEvent
      (fun p : ↥pool => reducedEquationLattice p.val F) B h ρ (groupCount β y) g z)).card : ℝ)
      / (univ : Finset G).card ≤ V * stageD β L y ^ (-a) := by
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) upper
  apply Nat.cast_le.mpr
  apply card_le_card
  intro g hg
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have hi := actual_event_index e pool hqN hd F B h ρ (groupCount β y) g z
    (mem_filter.mp hg).2 (γ g) (hγ g) ⌈y⌉₊ (Nat.ceil_pos.mpr hy)
    (fun p hmem => Nat.ceil_le.mpr (hp p hmem))
  rw [stageD, ← Real.rpow_mul hy.le, div_mul_cancel₀ _ hl.ne', Real.rpow_natCast]
  refine (pow_le_pow_left₀ hy.le (Nat.le_ceil y) _).trans ?_
  exact_mod_cast hi

end Q484.Quant
