import Q473Plus.Exact.LogLocalFactor
namespace Q473Plus.Exact
open NormedSpace Filter Topology Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {A V : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [ProperSpace A] [IsUltrametricDist A]
    [AddCommGroup V] [Module ℤ_[p] V] [TopologicalSpace V] [IsTopologicalAddGroup V]

theorem projected_factor (hr : 0 < (expSeries ℚ_[p] A).radius)
    (E : A →ₙ+* Module.End ℤ_[p] V) (ct : Continuous fun z : A × V => E z.1 z.2)
    (P : Module.End ℤ_[p] V) (one : E 1 = P) (proj : ∀ x, P (P x) = P x)
    (L : Submodule ℤ_[p] V) (compact : IsCompact (Submodule.map P L : Set V))
    (op : IsOpen (L : Set V)) :
    ∀ᶠ g in 𝓝 (1 : A), ∃ u : Module.End ℤ_[p] V,
      (Submodule.map P L).map u = Submodule.map P L ∧
      (∀ x, E (matrixLog hr g) x = E g (u x) - u x) := by
  let M := Submodule.map P L
  let _ : CompactSpace M := isCompact_iff_compactSpace.mp compact
  let f := fun z : A × M => E z.1 z.2.val - z.2.val
  have cf : Continuous f := (ct.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).sub (continuous_subtype_val.comp continuous_snd)
  let U := (Prod.fst '' (f ⁻¹' (L : Set V)ᶜ))ᶜ
  have hu : U ∈ 𝓝 (1 : A) := by
    apply (isClosedMap_fst_of_compactSpace _ (op.isClosed_compl.preimage cf)).isOpen_compl.mem_nhds
    rintro ⟨⟨a,x⟩,hx,ha⟩
    change a = 1 at ha
    subst a
    apply hx
    change E 1 x.val - x.val ∈ L
    have px : P x.val = x.val := by
      obtain ⟨z,_,hz⟩ := x.property
      rw [← hz,proj]
    rw [one,px,sub_self]
    exact L.zero_mem
  have keeps (y : A) (hy : y ∈ U) (x) (hx : x ∈ M) : P (E y x) ∈ M := by
    have h : E y x - x ∈ L := by
      by_contra hn
      exact hy ⟨(y,⟨x,hx⟩),hn,rfl⟩
    have e : P x = x := by obtain ⟨z,_,rfl⟩ := hx; exact proj z
    have m : P (E y x - x) ∈ M := ⟨_,h,rfl⟩
    rw [map_sub,e] at m
    exact (M.sub_mem_iff_left hx).mp m
  have pe (a : A) (x : V) : P (E a x) = E a x := by
    rw [← one,← mul_apply_eq_comp,← map_mul,one_mul]
  filter_upwards [log_local_factor hr U hu] with g hg
  obtain ⟨y,hy,hi,he⟩ := hg
  refine ⟨E y.val,le_antisymm ?_ ?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    simpa only [pe] using keeps _ hy _ hx
  · intro x hx
    have m := keeps _ hi _ hx
    rw [pe] at m
    refine ⟨_,m,?_⟩
    rw [← mul_apply_eq_comp,← map_mul,Units.mul_inv,one]
    obtain ⟨z,_,rfl⟩ := hx
    exact proj z
  · intro x
    rw [he,map_mul,map_sub,one,mul_apply_eq_comp,LinearMap.sub_apply,pe]
end Q473Plus.Exact
