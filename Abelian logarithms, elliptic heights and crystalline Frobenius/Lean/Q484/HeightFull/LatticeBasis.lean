import Q484.Height.Lattice

namespace Q484.Height

theorem integral_lattice_basis {p : ℕ} [Fact p.Prime] {I M : Type*}
    [Fintype I] [DecidableEq I] [AddCommGroup M] [Module ℤ_[p] M]
    (f : M →ₗ[ℤ_[p]] (I → ℤ_[p])) (hf : Function.Injective f) (a : ℕ)
    (ha : ∀ x : I → ℤ_[p], (p : ℤ_[p]) ^ a • x ∈ LinearMap.range f) :
    ∃ (e : Module.Basis I ℤ_[p] M) (J : Matrix I I ℤ),
      (∀ i j, f (e j) i = (J i j : ℤ_[p])) ∧ J.det ≠ 0 := by
  classical
  let g := ((p : ℤ_[p]) ^ a • LinearMap.id :
    (I → ℤ_[p]) →ₗ[ℤ_[p]] (I → ℤ_[p])).codRestrict (LinearMap.range f) ha
  have hg : Function.Injective g := by
    intro x y h
    funext i
    have hi := congrFun (congrArg Subtype.val h) i
    exact mul_left_cancel₀ (pow_ne_zero a (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero :
      (p : ℤ_[p]) ≠ 0)) hi
  have hd : Module.finrank ℤ_[p] (LinearMap.range f) =
      Module.finrank ℤ_[p] (I → ℤ_[p]) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective (LinearMap.range f).subtype_injective)
      (LinearMap.finrank_le_finrank_of_injective hg)
  let d : (I → ℤ_[p]) ≃ₗ[ℤ_[p]] LinearMap.range f :=
    LinearEquiv.ofFinrankEq _ _ hd.symm
  let b := (LinearMap.range f).subtype.comp d.toLinearMap
  let c := d.symm.toLinearMap.comp g
  have hbc : b.comp c = (p : ℤ_[p]) ^ a • LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (d (d.symm (g x))).val = (g x).val
    rw [LinearEquiv.apply_symm_apply]
  have hm := congrArg LinearMap.toMatrix' hbc
  rw [LinearMap.toMatrix'_comp, map_smul, LinearMap.toMatrix'_id] at hm
  obtain ⟨J, U, hu, hj, hn⟩ := integral_lattice_approximation _ _ a hm
  obtain ⟨u, rfl⟩ := hu
  let t : (I → ℤ_[p]) ≃ₗ[ℤ_[p]] (I → ℤ_[p]) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' u.val) (Matrix.toLin' u.inv)
      (by rw [← Matrix.toLin'_mul, u.val_inv, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, u.inv_val, Matrix.toLin'_one])
  let s := LinearEquiv.ofInjective f hf
  refine ⟨(Pi.basisFun ℤ_[p] I).map ((t.trans d).trans s.symm), J, ?_, hn⟩
  intro i j
  rw [Module.Basis.map_apply, Pi.basisFun_apply]
  change (s (s.symm (d (t (Pi.single j 1))))).val i = _
  rw [LinearEquiv.apply_symm_apply]
  have ht : LinearMap.toMatrix' t.toLinearMap = u.val := LinearMap.toMatrix'_toLin' _
  rw [← ht, ← LinearMap.toMatrix'_comp] at hj
  have hij := congrArg (fun A : Matrix I I ℤ_[p] => A i j) hj
  simp only [LinearMap.toMatrix'_apply] at hij
  exact hij.symm

end Q484.Height


