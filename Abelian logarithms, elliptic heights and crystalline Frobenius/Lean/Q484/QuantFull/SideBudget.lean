import Q484.ThetaPlace.Spaces
import Q484.Stopping.RationalIndex
import Q484.Quant.Budget

namespace Q484.QuantTheta
open Q484.MovingCompare Q484.Stopping
open scoped Classical
variable {κ J : Type} {N : ℕ}

def permute (e : J ≃ κ) (N : ℕ) : (κ → ZMod N) ≃+ (J → ZMod N) where
  toFun v := v ∘ e
  invFun v := v ∘ e.symm
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp
  map_add' _ _ := rfl

def pull (e : J ≃ κ) (W : Submodule ℚ (κ → ℚ)) : Submodule ℚ (J → ℚ) where
  carrier := {v | v ∘ e.symm ∈ W}
  zero_mem' := W.zero_mem
  add_mem' := fun hx hy => W.add_mem hx hy
  smul_mem' := fun c _ hx => W.smul_mem c hx

def latticeEquiv (e : J ≃ κ) (W : Submodule ℚ (κ → ℚ)) :
    rationalLattice W ≃ₗ[ℤ] lattice (pull e W) where
  toFun v := ⟨v.val ∘ e, by
    change (fun i => ((v.val (e (e.symm i))) : ℚ)) ∈ W
    simp only [Equiv.apply_symm_apply]
    exact v.property⟩
  invFun v := ⟨v.val ∘ e.symm, v.property⟩
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option maxHeartbeats 1200000 in
theorem permutedIndex (e : J ≃ κ) (W : Submodule ℚ (κ → ℚ))
    (S : AddSubgroup (κ → ZMod N)) :
    (S.map (permute e N).toAddMonoidHom ⊔
      (lattice (pull e W)).toAddSubgroup.map (reduceIntegral N)).index =
      (S ⊔ (rationalLattice W).toAddSubgroup.map (reduceIntegral N)).index := by
  have he : ((rationalLattice W).toAddSubgroup.map (reduceIntegral N)).map
      (permute e N).toAddMonoidHom = (lattice (pull e W)).toAddSubgroup.map (reduceIntegral N) := by
    ext y
    constructor
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨_,(latticeEquiv e W ⟨v,hv⟩).property,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      refine ⟨_,⟨_,((latticeEquiv e W).symm ⟨v,hv⟩).property,rfl⟩,?_⟩
      funext i
      change ((v (e.symm (e i))) : ZMod N) = (v i : ZMod N)
      rw [Equiv.symm_apply_apply]
  rw [← he, ← AddSubgroup.map_sup]
  exact AddSubgroup.index_map_equiv _ (permute e N)

theorem sideBudget [Fintype κ] {d k w : ℕ} (e : (Fin k → Fin d) ≃ κ)
    (S : AddSubgroup (κ → ZMod N)) (W : Submodule ℚ (κ → ℚ))
    (hw : 0 < w) (v : Module.Basis (Fin w) ℤ (rationalLattice W))
    {θ D η b q y : ℝ} (hD : 1 ≤ D) (hb : ∀ i, ‖(v i).val‖ ≤ Real.exp b)
    (hq : η + (1+θ)*exponent d k*k*w ≤ q)
    (hcost : q*Real.log D + w*b ≤ y)
    (hi : Real.exp y ≤ ((S ⊔ (rationalLattice W).toAddSubgroup.map (reduceIntegral N)).index : ℝ)) :
    Q484.ThetaPlace.satisfies θ (S.map (permute e N).toAddMonoidHom) D η (pull e W) := by
  refine ⟨w,hw,v.map (latticeEquiv e W),?_⟩
  rw [permutedIndex]
  have side (i : Fin w) : ‖((v.map (latticeEquiv e W)) i).val‖ ≤ Real.exp b := by
    apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
    intro t
    exact (norm_le_pi_norm (v i).val (e t)).trans (hb i)
  have hprod : (∏ i, ‖((v.map (latticeEquiv e W)) i).val‖) ≤ Real.exp ((w:ℝ)*b) := by
    rw [Real.exp_nat_mul]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : Fin w => Real.exp b) (fun i _ => norm_nonneg _)
      (fun i _ => side i)
  refine le_trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hD hq) hprod
    (by positivity) (Real.rpow_nonneg (zero_le_one.trans hD) _)) (le_trans ?_ hi)
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hD), ← Real.exp_add, mul_comm (Real.log D)]
  exact Real.exp_le_exp.mpr hcost

#print axioms sideBudget
end Q484.QuantTheta

