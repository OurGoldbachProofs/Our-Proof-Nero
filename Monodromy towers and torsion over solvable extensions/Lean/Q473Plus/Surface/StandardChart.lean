import Q473Plus.Surface.SimExp
import Q473Plus.Surface.IntegralExp
import Q473Plus.Surface.UnframedNear

namespace Q473Plus.Surface
open NormedSpace Matrix Filter Topology
variable {p : ℕ} [Fact p.Prime]

def standardDualGroup (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p])) : Prop :=
  ∀ g : Matrix.GeneralLinearGroup (Fin 4) ℤ_[p], g ∈ G ↔
    ∃ μ : ℤ_[p], ∀ X Y, standardPair ((g⁻¹).valᵀ *ᵥ X)
      ((g⁻¹).valᵀ *ᵥ Y) = μ * standardPair X Y

theorem unframed_inside (hr : 0 < (expSeries ℚ_[p] (SurfaceEnd p)).radius)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p])) (symp : standardDualGroup G) :
    ∀ᶠ k : ℕ in atTop, ∀ N : Module.End ℤ_[p] (Fin 4 → ℤ_[p]), standardSimLie N →
      ∃ g : G, exp (rationalOperator p (Matrix.toLin'.symm ((p : ℤ_[p])^k • N))) =
        rationalOperator p (g.val⁻¹).valᵀ := by
  filter_upwards [full_op_small _ (integral_exp_unit hr),
    full_op_small _ (Metric.eball_mem_nhds (0 : SurfaceEnd p) hr)] with k units small
  rintro N ⟨μ,hμ⟩
  obtain ⟨W,hW⟩ := units N
  let a := (p : ℤ_[p])^k
  let M := Matrix.toLin'.symm (a • N)
  let R := Matrix.toLin'.symm (a • (μ • LinearMap.id - N))
  have sum : R + M = (a*μ) • (1 : Matrix (Fin 4) (Fin 4) ℤ_[p]) := by
    apply Matrix.toLin'.injective
    rw [map_add,map_smul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
      ← smul_add,sub_add_cancel,smul_smul]
    simp
  have adj (X Y : Fin 4 → ℤ_[p]) : standardPair (M *ᵥ X) Y = standardPair X (R *ᵥ Y) := by
    unfold M R
    rw [← Matrix.toLin'_apply,← Matrix.toLin'_apply,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    have h := hμ X Y
    simp [standardPair] at h ⊢
    linear_combination a * h
  have sim := exp_sim_pair M R W.val adj (a*μ) sum (small N) (small _) hW
  let g : Matrix.GeneralLinearGroup (Fin 4) ℤ_[p] :=
    ⟨(W⁻¹).valᵀ,W.valᵀ,by rw [← transpose_mul,Units.mul_inv,transpose_one],
      by rw [← transpose_mul,Units.inv_mul,transpose_one]⟩
  have ev : (g⁻¹).valᵀ = W.val := transpose_transpose W.val
  have hg : g ∈ G := (symp g).mpr (by rw [ev]; exact sim)
  refine ⟨⟨g,hg⟩,?_⟩
  change exp (rationalOperator p M) = rationalOperator p (g⁻¹).valᵀ
  rw [ev]
  exact hW

theorem standard_chart (bch : SurfaceBCH p)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p])) [CompactSpace G]
    (symp : standardDualGroup G) (F : (SurfaceEnd p)ˣ) :
    ∃ k, localSimilitudeChart F (dualFrame G F) k := by
  have hr : 0 < (expSeries ℚ_[p] (SurfaceEnd p)).radius := by
    obtain ⟨_,_,hr,_⟩ := bch
    exact hr
  exact framed_chart bch G F (unframed_inside hr G symp)
    (Eventually.of_forall (unframed_near hr G fun g => (symp g.val).mp g.property))

end Q473Plus.Surface
