import Q473Plus.Exact.ClosedDifference
open Module Matrix Set Filter
namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))

noncomputable def rationalTranspose (g : H) : Module.End ℤ_[p] (N → ℚ_[p]) :=
  (Matrix.toLin' (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix g.val.val)ᵀ)).restrictScalars ℤ_[p]

theorem transpose_continuous :
    Continuous fun z : H × (N → ℚ_[p]) => rationalTranspose H z.1 z.2 := by
  apply continuous_pi
  intro i
  change Continuous fun z : H × (N → ℚ_[p]) => ∑ j : N,
    ((z.1.val.val j i : ℤ_[p]) : ℚ_[p]) * z.2 j
  apply continuous_finsetSum
  intro j _
  have c : Continuous (fun z : H × (N → ℚ_[p]) => z.1.val.val) :=
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)
  have d : Continuous (fun z : H × (N → ℚ_[p]) => z.1.val.val j i) := c.matrix_elem j i
  have e : Continuous (fun z : H × (N → ℚ_[p]) => (z.1.val.val j i : ℚ_[p])) :=
    continuous_subtype_val.comp d
  exact e.mul ((continuous_apply j).comp continuous_snd)

theorem transpose_integral (h : ℕ) (g : Subgroup.derivedSeries H h) (x : N → ℤ_[p]) :
    integralInclusion (integralTranspose H h g x) =
      rationalTranspose H g.val (integralInclusion x) := by
  ext i
  change ((∑ j : N, g.val.val.val j i * x j : ℤ_[p]) : ℚ_[p]) =
    ∑ j : N, (g.val.val.val j i : ℚ_[p]) * (x j : ℚ_[p])
  exact (map_sum (algebraMap ℤ_[p] ℚ_[p]) _ _).trans
    (Finset.sum_congr rfl fun j _ => map_mul (algebraMap ℤ_[p] ℚ_[p]) _ _)

theorem subgroup_difference {G : Type} [Group G] [TopologicalSpace G]
    (D : Subgroup G) (a : D → Module.End ℤ_[p] (N → ℤ_[p]))
    (b : G → Module.End ℤ_[p] (N → ℚ_[p]))
    (eq : ∀ g x, integralInclusion (a g x) = b g.val (integralInclusion x))
    (ct : Continuous fun z : G × (N → ℚ_[p]) => b z.1 z.2) :
    (differenceLattice a).map integralInclusion =
      differencesOn b (LinearMap.range integralInclusion) (closure (D : Set G)) := by
  apply p_adic_difference (D : Set G) a b eq
  intro x
  exact ct.comp (show Continuous (fun g : G => (g,x)) from continuous_id.prodMk continuous_const)

theorem transpose_difference (h : ℕ) :
    (integralCoinvariants H h).map integralInclusion =
      differencesOn (rationalTranspose H) (LinearMap.range integralInclusion)
        (closure (Subgroup.derivedSeries H h : Set H)) := by
  unfold integralCoinvariants
  exact subgroup_difference (Subgroup.derivedSeries H h) (integralTranspose H h)
    (rationalTranspose H) (transpose_integral H h) (transpose_continuous H)
end Q473Plus.Exact
