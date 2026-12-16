import Q473Plus.Elliptic.AdelicEnds
namespace Q473Plus.Elliptic
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge Matrix
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  {N : Type} [Fintype N] [DecidableEq N]

theorem integer_ends_of_finite_adelic (analytic : GeometricUniformisation)
    (A : AbelianVariety K) (hd : 0 < A.dim) (C : LayerCoordinates p N A.Points)
    (B : (N → ℤ_[p]) →ₗ[ℤ_[p]] (N → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p])
    (alt : ∀ x, B x x = 0) (w v : N → ℤ_[p]) (hw : B w v = 1)
    {F : ℕ → Type*} [∀ i, Group (F i)] (ρ : Gal K →* ∀ i, F i)
    (idx : ρ.range.index ≠ 0)
    (j : F p →* Matrix.GeneralLinearGroup N ℤ_[p])
    (compat : j.comp ((Pi.evalMonoidHom F p).comp ρ) = LayerCoordinates.representation (Gal K) C)
    (full : ∀ e : (N → ℤ_[p]) ≃ₗ[ℤ_[p]] (N → ℤ_[p]),
      (∀ x y, B (e x) (e y) = B x y) → ∃ g, ∀ x, (j g).val.mulVec x = e x) :
    Nonempty (↥(geometricEndRing A) ≃+* ℤ) := by
  classical
  apply integer_iso analytic A hd
  intro r
  obtain ⟨H,fin,comm⟩ := finite_commuting analytic A
  have hc (σ : Gal K) (hσ : σ ∈ H) (x : N → ℤ_[p]) :
      integralMap C C r.val (linearTate A C σ x) = linearTate A C σ (integralMap C C r.val x) := by
    have h := congrArg (fun M : Matrix N N ℤ_[p] => M.mulVec x)
      (matrix_natural C C r.val σ (comm σ hσ r))
    rw [← mulVec_mulVec,← mulVec_mulVec] at h
    unfold tateMatrix at h
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at h
    exact h
  have fi : (H.map ρ).index ≠ 0 := by
    rw [Subgroup.index_map]
    exact mul_ne_zero (fun h => fin (Nat.eq_zero_of_zero_dvd
      (h ▸ Subgroup.index_dvd_of_le (show H ≤ H ⊔ ρ.ker from le_sup_left)))) idx
  have scalar : ∃ a : ℤ_[p], ∀ x, integralMap C C r.val x = a • x := by
    apply scalar_of_transvections B alt w v hw
    intro x
    obtain ⟨g,hg⟩ := full _ (transvection_preserves B alt x)
    let u := Function.update (1 : ∀ i, F i) p g
    obtain ⟨m,hm,_,σ,hσ,eq⟩ := Subgroup.exists_pow_mem_of_index_ne_zero fi u
    have power (k : ℕ) (y : N → ℤ_[p]) :
        (j ((u^k : ∀ i, F i) p)).val.mulVec y = y + ((k : ℤ_[p]) * B y x) • x := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ',Pi.mul_apply,map_mul,Units.val_mul,← mulVec_mulVec,ih,
          show u p = g from Function.update_self _ _ _,hg]
        change _ + B _ x • x = _
        simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,alt,
          smul_zero,add_zero,Nat.cast_succ,add_mul,one_mul,add_smul,add_assoc]
    have act (y : N → ℤ_[p]) : linearTate A C σ y = y + ((m : ℤ_[p]) * B y x) • x := by
      change (LayerCoordinates.representation (Gal K) C σ).val.mulVec y = _
      rw [← compat]
      change (j (ρ σ p)).val.mulVec y = _
      rw [eq,power]
    refine ⟨(m : ℤ_[p]),Nat.cast_ne_zero.mpr (by omega),fun y => ?_⟩
    rw [← act,← act,hc σ hσ]
  obtain ⟨a,ha⟩ := scalar
  exact integral_of_tate_scalar analytic A hd C r a ha

end Q473Plus.Elliptic
