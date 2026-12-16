import Mathlib

namespace Q484.Tubes

/-- Split off the prescribed vector as the last complex coordinate. -/
theorem exists_split_field {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] {V : Type*} [NormedAddCommGroup V] [NormedSpace K V]
    [FiniteDimensional K V] {g : ℕ} (hd : Module.finrank K V = g + 1)
    {v : V} (hv : v ≠ 0) :
    ∃ e : V ≃L[K] ((Fin g → K) × K), e v = (0, 1) := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K hv
  let f : V →ₗ[K] K := (φ v)⁻¹ • φ
  have hf : f v = 1 := by simp [f, hφ]
  have onto : Function.Surjective f := fun z => ⟨z • v, by simp [hf]⟩
  have dim := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_self, hd] at dim
  let b : (Fin g → K) ≃ₗ[K] LinearMap.ker f :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin]; omega)
  let L : ((Fin g → K) × K) →ₗ[K] V :=
    { toFun := fun x => (b x.1 : V) + x.2 • v
      map_add' := by intros; simp [add_smul, add_add_add_comm]
      map_smul' := by intros; simp [smul_add, smul_smul] }
  have proj (x : (Fin g → K) × K) : f (L x) = x.2 := by
    have hb : f (b x.1 : V) = 0 := (b x.1).property
    change f ((b x.1 : V) + x.2 • v) = x.2
    rw [map_add, hb, map_smul, hf, zero_add, smul_eq_mul, mul_one]
  have inj : Function.Injective L := by
    intro x y h
    have hz : x.2 = y.2 := by rw [← proj x, ← proj y, h]
    change (b x.1 : V) + x.2 • v = (b y.1 : V) + y.2 • v at h
    rw [hz] at h
    exact Prod.ext (b.injective (Subtype.ext (add_right_cancel h))) hz
  have eq : Module.finrank K ((Fin g → K) × K) = Module.finrank K V := by
    simp [Module.finrank_prod, hd]
  let E := LinearEquiv.ofBijective L
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj⟩
  refine ⟨E.symm.toContinuousLinearEquiv, ?_⟩
  change E.symm v = (0, 1)
  apply E.injective
  rw [E.apply_symm_apply]
  change v = (b 0 : V) + (1 : K) • v
  simp

theorem exists_split {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {g : ℕ} (hd : Module.finrank ℂ V = g + 1)
    {v : V} (hv : v ≠ 0) :
    ∃ e : V ≃L[ℂ] ((Fin g → ℂ) × ℂ), e v = (0, 1) :=
  exists_split_field hd hv

end Q484.Tubes

