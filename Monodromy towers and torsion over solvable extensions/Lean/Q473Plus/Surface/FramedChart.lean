import Q473Plus.Surface.ChartConj
import Q473Plus.Surface.FullSmall
import Q473Plus.Surface.DualContinuous
import Q473Plus.Surface.LocalProfile

namespace Q473Plus.Surface
open NormedSpace Filter Topology Matrix
variable {p : ℕ} [Fact p.Prime]

theorem framed_chart (bch : SurfaceBCH p)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p]))
    (F : (SurfaceEnd p)ˣ)
    (inside : ∀ᶠ k : ℕ in atTop, ∀ N : Module.End ℤ_[p] (Fin 4 → ℤ_[p]), standardSimLie N →
      ∃ g : G, exp (rationalOperator p (Matrix.toLin'.symm ((p : ℤ_[p])^k • N))) =
        rationalOperator p (g.val⁻¹).valᵀ)
    (near : ∀ᶠ d : ℕ in atTop, ∀ᶠ g in 𝓝 (1 : G), ∃ N : Module.End ℤ_[p] (Fin 4 → ℤ_[p]),
      standardSimLie N ∧ exp (rationalOperator p (Matrix.toLin'.symm ((p : ℤ_[p])^d • N))) =
        rationalOperator p (g.val⁻¹).valᵀ) :
    ∃ k, localSimilitudeChart F (dualFrame G F) k := by
  obtain ⟨_,_,hr,P,nbhd,ball,_⟩ := bch
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((inside.and near).and (full_op_small _ nbhd))
  refine ⟨k,dualFrame_injective G F, dualFrame_continuous G F, ?_, ?_⟩
  · intro N hN
    obtain ⟨g,hg⟩ := (hk k le_rfl).1.1 N hN
    refine ⟨g,?_⟩
    rw [chart_exp_conj F _ (ball _ ((hk k le_rfl).2 N)),hg]
    rfl
  · intro d hd
    filter_upwards [(hk d hd).1.2] with g hg
    obtain ⟨N,hN,eq⟩ := hg
    refine ⟨N,hN,?_⟩
    rw [chart_exp_conj F _ (ball _ ((hk d hd).2 N)),eq]
    rfl

end Q473Plus.Surface
