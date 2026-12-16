import Q473Plus.Surface.DualFrame
import Q473Plus.Surface.BracketExponential

namespace Q473Plus.Surface
open Q473Plus.Exact NormedSpace Matrix Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1600000 in
theorem zero_image (hr : 0 < (expSeries ℚ_[p] (SurfaceEnd p)).radius)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p]))
    (D c a b v w : ℤ_[p]) (L j : ℕ) (hj : 4*L+3 ≤ j)
    (E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D ((p : ℤ_[p])^L) v w)
    (F : (SurfaceEnd p)ˣ)
    (hF : ∀ X, F.val (rationalVector p X) = rationalVector p (E X).val)
    (small : ∀ x ∈ (scaledF D ((p : ℤ_[p])^L) c a b p j).map (rationalOperator p),
      x ∈ Metric.eball (0 : SurfaceEnd p) (expSeries ℚ_[p] (SurfaceEnd p)).radius)
    (left : ∀ x ∈ (scaledF D ((p : ℤ_[p])^L) c a b p j).map (rationalOperator p),
      matrixLog hr (exp x) = x)
    (mem : ∀ g : (SurfaceEnd p)ˣ, g ∈ (dualFrame H F).range ↔
      ∃ x ∈ (scaledF D ((p : ℤ_[p])^L) c a b p j).map (rationalOperator p), exp x = g.val) :
    (integralCoinvariants H 0).toAddSubgroup.index =
      ((surfaceProduct D ((p : ℤ_[p])^L) c a b v w).toAddSubgroup.map
        (fourScale p j)).relIndex (surfaceP D ((p : ℤ_[p])^L) v w).toAddSubgroup := by
  let T := scaledF D ((p : ℤ_[p])^L) c a b p j
  have lift (i : Subgroup.derivedSeries H 0) :
      ∃ M ∈ T, exp (rationalOperator p M) = (dualFrame H F (i.val⁻¹)).val := by
    obtain ⟨_,⟨M,hM,rfl⟩,eq⟩ := (mem _).mp (show dualFrame H F (i.val⁻¹) ∈
      (dualFrame H F).range from ⟨_,rfl⟩)
    exact ⟨M,hM,eq⟩
  choose log hl eq using lift
  have span : Submodule.span ℤ_[p] (Set.range log) = T := by
    apply le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hl i))
    intro M hM
    have hm : rationalOperator p M ∈ T.map (rationalOperator p) := ⟨M,hM,rfl⟩
    obtain ⟨u,hu⟩ := isUnit_exp_of_mem_ball (small _ hm)
    obtain ⟨g,hg⟩ := (mem u).mpr ⟨_,hm,hu.symm⟩
    let i : Subgroup.derivedSeries H 0 := ⟨g⁻¹,Subgroup.mem_top _⟩
    have e : i.val⁻¹ = g := inv_inv g
    have ex := eq i
    rw [e,hg,hu] at ex
    have same : log i = M := by
      apply rationalOperator_inj p
      exact (left _ ⟨_,hl i,rfl⟩).symm.trans ((congrArg (matrixLog hr) ex).trans (left _ hm))
    exact Submodule.subset_span ⟨i,same⟩
  have error (i : Subgroup.derivedSeries H 0) (X : Fin 4 → ℤ_[p]) :
      (E (integralTranspose H 0 i X-X)).val - log i *ᵥ (E X).val ∈
      Ideal.span {(p : ℤ_[p])} •
        (surfaceProduct D ((p : ℤ_[p])^L) c a b v w).map ((p : ℤ_[p])^j • LinearMap.id) := by
    have div : ∃ N, log i = (p : ℤ_[p]) • N := by
      obtain ⟨N,_,en⟩ := hl i
      change (p : ℤ_[p])^j • N = log i at en
      refine ⟨(p : ℤ_[p])^(j-1) • N,?_⟩
      rw [← en,smul_smul,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ j)]
    obtain ⟨f,sum,term⟩ := integral_exp_action _ (small _ ⟨_,hl i,rfl⟩) (log i) div
      (E X).val (E (integralTranspose H 0 i X)).val (rationalVector p)
      (rationalVector_continuous p) (rationalVector_inj p)
      (ContinuousLinearMap.apply ℚ_[p] (Fin 4 → ℚ_[p]) (rationalVector p (E X).val))
      (rationalOperator_pow (E X).val (log i)) (by rw [eq]; exact dualFrame_action H E F hF 0 i X)
    rw [map_sub]
    exact surface_exp_error D c a b v w L j hj (hl i) (E X).property _ f sum term
  let f := (frameEmbedding E).toAddMonoidHom
  have inj : Function.Injective f := fun _ _ h => E.injective (Subtype.ext h)
  have hr : f.range = (surfaceP D ((p : ℤ_[p])^L) v w).toAddSubgroup := by
    ext X
    constructor
    · rintro ⟨Y,rfl⟩
      exact (E Y).property
    · intro hX
      exact ⟨E.symm ⟨X,hX⟩,congrArg Subtype.val (E.apply_symm_apply ⟨X,hX⟩)⟩
  let T := integralCoinvariants H 0
  have hm : T.toAddSubgroup.map f =
      (surfaceProduct D ((p : ℤ_[p])^L) c a b v w).toAddSubgroup.map (fourScale p j) :=
    congrArg Submodule.toAddSubgroup
      (surface_near_image D c a b v w L j (by omega) E
        (integralTranspose H 0) log span error)
  rw [← hm,← hr,← AddSubgroup.index_comap]
  have eq : (T.toAddSubgroup.map f).comap f = T.toAddSubgroup := by
    ext X
    constructor
    · rintro ⟨Y,hY,eq⟩
      exact inj eq ▸ hY
    · exact fun h => ⟨X,h,rfl⟩
  rw [eq]

end Q473Plus.Surface


