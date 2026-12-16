import Q473Plus.Surface.RationalOpen
import Q473Plus.Surface.IntegralTangent

namespace Q473Plus.Surface
open Q473Plus.Cad NormedSpace Matrix Filter Topology
variable {p : ℕ} [Fact p.Prime]

theorem unframed_near (hr : 0 < (expSeries ℚ_[p] (SurfaceEnd p)).radius)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p])) [CompactSpace G]
    (sim : ∀ g : G, ∃ μ : ℤ_[p], ∀ X Y, standardPair ((g.val⁻¹).valᵀ *ᵥ X)
      ((g.val⁻¹).valᵀ *ᵥ Y) = μ * standardPair X Y) (d : ℕ) :
    ∀ᶠ g in 𝓝 (1 : G), ∃ N : Module.End ℤ_[p] (Fin 4 → ℤ_[p]),
      standardSimLie N ∧ exp (rationalOperator p (Matrix.toLin'.symm ((p : ℤ_[p])^d • N))) =
        rationalOperator p (g.val⁻¹).valᵀ := by
  let ρ := dualFrame G 1
  have ct : Continuous (fun g : G => (ρ g).val) :=
    Units.continuous_val.comp (dualFrame_continuous G 1)
  have emb : IsEmbedding (fun g : G => (ρ g).val) :=
    (ct.isClosedEmbedding fun _ _ eq => dualFrame_injective G 1 (Units.ext eq)).isEmbedding
  have lim : Tendsto (fun g : G => (ρ g).val) (𝓝 1) (𝓝 1) := by
    simpa using ct.tendsto 1
  filter_upwards [small_logs_tangent hr ρ emb ⊤ isCompact_univ,
    lim.eventually (exp_matrixLog hr),
    ((matrixLog_tendsto hr).comp lim).eventually (deep_rational_open p d)] with g ht he hg
  obtain ⟨N,hN⟩ := hg
  refine ⟨N,integral_tangent G sim N ?_,?_⟩
  · have H := ht (Subgroup.mem_top g)
    change matrixLog hr (ρ g).val ∈ curveSpace ℚ_[p] ρ ⊤ at H
    change rationalOperator p (Matrix.toLin'.symm ((p : ℤ_[p])^d • N)) =
      matrixLog hr (ρ g).val at hN
    rw [← hN,map_smul,map_smul,← IsScalarTower.algebraMap_smul ℚ_[p]] at H
    let s := algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p])^d)
    have hs : s ≠ 0 := fun h => pow_ne_zero d (NeZero.ne (p : ℤ_[p])) (Subtype.ext h)
    have m := (curveSpace ℚ_[p] ρ ⊤).smul_mem s⁻¹ H
    rw [inv_smul_smul₀ hs] at m
    exact m
  · rw [hN]
    change exp (matrixLog hr (ρ g).val) = _
    rw [he]
    change (1 : SurfaceEnd p) * rationalOperator p (g.val⁻¹).valᵀ *
      ((1 : (SurfaceEnd p)ˣ)⁻¹).val = _
    rw [inv_one,Units.val_one,one_mul,mul_one]

end Q473Plus.Surface

