import Q484.MovingCompare.BasisSideBudget
import Q484.MovingCompare.TileBudget
import Q484.MovingCompare.TileScale

namespace Q484.MovingCompare
open Q484.Scales Q484.Tensor Q484.Stopping Filter Real

theorem lattice_width {d k w : ℕ} {W : Submodule ℚ ((Fin k → Fin d) → ℚ)}
    (v : Module.Basis (Fin w) ℤ (lattice W)) : w ≤ d^k := by
  have h := Submodule.finrank_le (lattice W)
  rw [Module.finrank_eq_card_basis v, Fintype.card_fin, Module.finrank_pi,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  exact h

theorem eventual_basis_tile {m D : ℕ → ℕ} (scale : PaperScale m D) (d : ℕ) {k : ℕ}
    (hk : 0 < k) (b : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ N f : ℕ, 0 < f → f ≤ auxU k (m i) →
    ∀ (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
      (W : Submodule ℚ ((Fin k → Fin d) → ℚ)), satisfies S (D i) η W →
    let idx := (S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index
    ∃ w : ℕ, 0 < w ∧ ∃ v : Module.Basis (Fin w) ℤ (lattice W),
      (D i:ℝ) ^ (η + 2 * exponent d k * k * w) * (∏ j, ‖(v j).val‖) ≤ idx ∧
      let q := sideMultiplier (fun j => ‖(v j).val‖) (D i) (2 * exponent d k * k) η
      (∀ j, 0 < q j) ∧ ((∏ j, q j : ℕ) : ℝ) / idx ≤
        (2 : ℝ)^w * exp (-(η/2 * log (D i))) ∧
      (∏ j, q j) * f * 2 * (auxU k (m i))^b ≤ idx := by
  filter_upwards [eventual_tile_size scale hk (d^k) b hη,
    scale.D_top.eventually (eventually_ge_atTop 1)] with i hsize hD
  intro N f hf hfu S W hs idx
  obtain ⟨w,hw,v,hbudget,hq,hq'⟩ := basisSideBudget (by exact_mod_cast hD : (1:ℝ) ≤ D i) hη.le hs
  refine ⟨w,hw,v,hbudget,hq,hq',?_⟩
  have hidx : 0 < (idx:ℝ) := by
    refine lt_of_lt_of_le ?_ hbudget
    exact mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < D i from hD)) _)
      (Finset.prod_pos fun j _ => norm_pos_iff.mpr (fun hj => v.ne_zero j (Subtype.ext hj)))
  exact tile_budget (Nat.cast_pos.mp hidx) hf (hf.trans_le hfu) hq'
    (hsize w f (lattice_width v) hf hfu)

end Q484.MovingCompare
