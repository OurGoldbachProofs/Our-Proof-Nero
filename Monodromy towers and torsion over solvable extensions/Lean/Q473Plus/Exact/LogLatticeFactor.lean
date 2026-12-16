import Q473Plus.Exact.LogLocalFactor
namespace Q473Plus.Exact
open NormedSpace Filter Topology Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {A V : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [ProperSpace A] [IsUltrametricDist A]
    [AddCommGroup V] [Module ℤ_[p] V] [TopologicalSpace V]

theorem log_lattice_factor (hr : 0 < (expSeries ℚ_[p] A).radius)
    (E : A →+* Module.End ℤ_[p] V) (ct : Continuous fun z : A × V => E z.1 z.2)
    (L : Submodule ℤ_[p] V) (compact : IsCompact (L : Set V)) (op : IsOpen (L : Set V)) :
    ∀ᶠ g in 𝓝 (1 : A), ∃ u : Module.End ℤ_[p] V, L.map u = L ∧
      ∀ x, E (matrixLog hr g) x = E g (u x) - u x := by
  letI : CompactSpace L := isCompact_iff_compactSpace.mp compact
  let f := fun z : A × L => E z.1 z.2.val
  have cf : Continuous f := ct.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let U := (Prod.fst '' (f ⁻¹' (L : Set V)ᶜ))ᶜ
  have hu : U ∈ 𝓝 (1 : A) := by
    apply (isClosedMap_fst_of_compactSpace _ (op.isClosed_compl.preimage cf)).isOpen_compl.mem_nhds
    rintro ⟨⟨a,x⟩,hx,ha⟩
    change a = 1 at ha
    subst a
    apply hx
    change E 1 x.val ∈ L
    rw [map_one]
    exact x.property
  have keeps (y : A) (hy : y ∈ U) (x) (hx : x ∈ L) : E y x ∈ L := by
    by_contra hn
    exact hy ⟨(y,⟨x,hx⟩),hn,rfl⟩
  filter_upwards [log_local_factor hr U hu] with g hg
  obtain ⟨y,hy,hi,he⟩ := hg
  refine ⟨E y.val,le_antisymm ?_ ?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact keeps _ hy _ hx
  · intro x hx
    refine ⟨_,keeps _ hi _ hx,?_⟩
    rw [← mul_apply_eq_comp,← map_mul,Units.mul_inv,map_one]
    rfl
  · intro x
    rw [he,map_mul,map_sub,map_one,mul_apply_eq_comp,LinearMap.sub_apply]
    rfl
end Q473Plus.Exact
