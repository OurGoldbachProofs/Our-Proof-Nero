import Q473Plus.Surface.ScalarGroup

namespace Q473Plus.Surface
open NormedSpace Filter Topology
variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

set_option maxHeartbeats 1100000 in
theorem open_local_preimage (D c a b v w e f q : ℤ_[p]) (L j : ℕ)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) (hq : 2*q = 1) (hc : c ∣ (p : ℤ_[p])^L)
    (F : (SurfaceEnd p)ˣ)
    (hF : ∀ X, F.val (rationalVector p X) = rationalVector p
      (symplecticBasis D ((p : ℤ_[p])^L) v w e f q (pow_ne_zero L (NeZero.ne _)) he hf hq X).val)
    (ι : G →* (SurfaceEnd p)ˣ)
    (chart : ∀ᶠ g in 𝓝 (1 : G), ∃ N : Module.End ℤ_[p] (Fin 4 → ℤ_[p]),
      standardSimLie N ∧ exp (chartOperator F ((p : ℤ_[p])^(j+6*L) • N)) = (ι g).val)
    (U Z : Subgroup (SurfaceEnd p)ˣ)
    (mem : ∀ g : (SurfaceEnd p)ˣ, g ∈ U ↔
      ∃ x ∈ (scaledF D ((p : ℤ_[p])^L) c a b p j).map (rationalOperator p), exp x = g.val)
    (mz : ∀ g : (SurfaceEnd p)ˣ, g ∈ Z ↔ ∃ x ∈ scalarLattice p j, exp x = g.val)
    (small : ∀ x ∈ (scaledF D ((p : ℤ_[p])^L) c a b p j).map (rationalOperator p),
      x ∈ Metric.eball (0 : SurfaceEnd p) (expSeries ℚ_[p] (SurfaceEnd p)).radius)
    (sm : ∀ x ∈ scalarLattice p j,
      x ∈ Metric.eball (0 : SurfaceEnd p) (expSeries ℚ_[p] (SurfaceEnd p)).radius) :
    IsOpen (((U ⊔ Z).comap ι : Subgroup G) : Set G) := by
  apply Subgroup.isOpen_of_mem_nhds (g := (1 : G))
  filter_upwards [chart] with g hg
  obtain ⟨N,hN,eq⟩ := hg
  obtain ⟨M,hM,s,es⟩ := chartOperator_lift D c a b v w e f q L j he hf hq hc F hF N hN
  let t := (p : ℤ_[p])^j*s
  have hX := small (rationalOperator p M) ⟨M,hM,rfl⟩
  have hz : t • (1 : SurfaceEnd p) ∈ scalarLattice p j := (scalar_mem _ _).mpr ⟨s,rfl⟩
  have hZ := sm _ hz
  rw [es,exp_add_of_commute_of_mem_ball (scalar_commute _ t) hX hZ] at eq
  obtain ⟨u,hu⟩ := isUnit_exp_of_mem_ball hX
  obtain ⟨z,ez⟩ := isUnit_exp_of_mem_ball hZ
  have hu' : u ∈ U := (mem u).mpr ⟨_,⟨M,hM,rfl⟩,hu.symm⟩
  have hz' : z ∈ Z := (mz z).mpr ⟨_,hz,ez.symm⟩
  have prod : u*z = ι g := by
    apply Units.ext
    rw [Units.val_mul,hu,ez,eq]
  change ι g ∈ U ⊔ Z
  rw [← prod]
  exact Subgroup.mul_mem _ ((show U ≤ U ⊔ Z from le_sup_left) hu')
    ((show Z ≤ U ⊔ Z from le_sup_right) hz')

end Q473Plus.Surface
