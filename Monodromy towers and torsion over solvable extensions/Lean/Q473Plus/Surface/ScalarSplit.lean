import Q473Plus.Surface.ChartOperator

namespace Q473Plus.Surface
open NormedSpace Matrix Filter Topology
variable {p : ℕ} [Fact p.Prime]

theorem scalar_commute (X : SurfaceEnd p) (s : ℤ_[p]) :
    Commute X (s • (1 : SurfaceEnd p)) := by
  show X * (s • (1 : SurfaceEnd p)) = (s • (1 : SurfaceEnd p)) * X
  apply ContinuousLinearMap.ext
  intro v
  exact map_smul X (s : ℚ_[p]) v

theorem surface_scalar_split (U : Subgroup (SurfaceEnd p)ˣ)
    (T : Submodule ℤ_[p] (SurfaceEnd p))
    (mem : ∀ g : (SurfaceEnd p)ˣ, g ∈ U ↔ ∃ x ∈ T, exp x = g.val)
    (g : (SurfaceEnd p)ˣ) (X : SurfaceEnd p) (hX : X ∈ T) (s : ℤ_[p])
    (small : X ∈ Metric.eball (0 : SurfaceEnd p) (expSeries ℚ_[p] (SurfaceEnd p)).radius)
    (sm : s • (1 : SurfaceEnd p) ∈ Metric.eball (0 : SurfaceEnd p) (expSeries ℚ_[p] (SurfaceEnd p)).radius)
    (eq : exp (X+s • (1 : SurfaceEnd p)) = g.val) :
    g ∈ U ⊔ Subgroup.center (SurfaceEnd p)ˣ := by
  obtain ⟨u,hu⟩ := isUnit_exp_of_mem_ball small
  obtain ⟨z,hz⟩ := isUnit_exp_of_mem_ball sm
  have hu' : u ∈ U := (mem u).mpr ⟨X,hX,hu.symm⟩
  have hz' : z ∈ Subgroup.center (SurfaceEnd p)ˣ := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,hz]
    exact (scalar_commute y.val s).exp_right.eq
  have prod : u*z = g := by
    apply Units.ext
    rw [Units.val_mul,hu,hz,← exp_add_of_commute_of_mem_ball (scalar_commute X s) small sm,eq]
  rw [← prod]
  exact Subgroup.mul_mem _ ((show U ≤ U ⊔ Subgroup.center (SurfaceEnd p)ˣ from le_sup_left) hu')
    ((show Subgroup.center (SurfaceEnd p)ˣ ≤ U ⊔ Subgroup.center (SurfaceEnd p)ˣ from le_sup_right) hz')

end Q473Plus.Surface
