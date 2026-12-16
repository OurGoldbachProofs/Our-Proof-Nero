import Q473Plus.Surface.ScalarSplit
import Q473Plus.Surface.ExpSquare

namespace Q473Plus.Surface
open NormedSpace Q473Plus.Exact Q473Plus.Cad Filter Topology
variable {p : ℕ} [Fact p.Prime]

noncomputable def scalarLattice (p : ℕ) [Fact p.Prime] (j : ℕ) : Submodule ℤ_[p] (SurfaceEnd p) :=
  Submodule.span ℤ_[p] {((p : ℤ_[p])^j) • (1 : SurfaceEnd p)}

theorem scalar_mem (j : ℕ) (X : SurfaceEnd p) :
    X ∈ scalarLattice p j ↔ ∃ s : ℤ_[p], ((p : ℤ_[p])^j*s) • (1 : SurfaceEnd p) = X := by
  rw [scalarLattice,Submodule.mem_span_singleton]
  simp only [smul_smul,mul_comm _ ((p : ℤ_[p])^j)]

theorem scalar_small (P : Submodule ℤ_[p] (SurfaceEnd p))
    (nbhd : (P : Set (SurfaceEnd p)) ∈ 𝓝 0) :
    ∀ᶠ j : ℕ in atTop, scalarLattice p j ≤ P := by
  letI := surface_continuous_smul p
  have lt : ‖(p : ℤ_[p])‖ < 1 := by
    change ‖((p : ℤ_[p]) : ℚ_[p])‖ < 1
    simpa using (Padic.norm_p_lt_one (p := p))
  have lim := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).smul_const (1 : SurfaceEnd p)
  have hz : (0 : ℤ_[p]) • (1 : SurfaceEnd p) = 0 := by
    apply ContinuousLinearMap.ext
    intro X
    exact zero_smul ℚ_[p] X
  rw [hz] at lim
  filter_upwards [lim.eventually nbhd] with j hj
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hj)

theorem scalar_group (hr : 0 < (expSeries ℚ_[p] (SurfaceEnd p)).radius)
    (j : ℕ) (small : ∀ x ∈ scalarLattice p j,
      x ∈ Metric.eball (0 : SurfaceEnd p) (expSeries ℚ_[p] (SurfaceEnd p)).radius)
    (left : ∀ x ∈ scalarLattice p j, matrixLog hr (exp x) = x) :
    ∃ Z : Subgroup (SurfaceEnd p)ˣ, Z ≤ Subgroup.center (SurfaceEnd p)ˣ ∧
      ∀ g : (SurfaceEnd p)ˣ, g ∈ Z ↔ ∃ x ∈ scalarLattice p j, exp x = g.val := by
  have central (x : SurfaceEnd p) (y : SurfaceEnd p) (hy : y ∈ scalarLattice p j) :
      Commute x y := by
    obtain ⟨s,rfl⟩ := (scalar_mem j y).mp hy
    exact scalar_commute x _
  obtain ⟨Z,mem,_⟩ := expSubgroup hr _ small left (by
    intro x hx y hy
    refine ⟨0,(scalarLattice p j).zero_mem,?_⟩
    rw [smul_zero,add_zero,exp_add_of_commute_of_mem_ball (central x y hy) (small x hx) (small y hy)])
  refine ⟨Z,?_,mem⟩
  intro g hg
  obtain ⟨x,hx,ex⟩ := (mem g).mp hg
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,← ex]
  exact (central y.val x hx).exp_right.eq

end Q473Plus.Surface

