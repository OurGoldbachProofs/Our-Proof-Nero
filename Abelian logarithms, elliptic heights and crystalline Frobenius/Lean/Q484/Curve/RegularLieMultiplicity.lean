import Q484.Rank.TensorPower

namespace Q484.Curve
open Module Q484.Rank
open scoped TensorProduct
set_option maxHeartbeats 1400000

theorem regularPiRank {F X Y : Type*} [Field F] [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] {r : ℕ}
    (T : X ≃ₗ[F] (Fin r → Y)) (f : Module.End F X) (g : Module.End F Y)
    (h : ∀ x i, T (f x) i = g (T x i)) :
    finrank F (LinearMap.range f) = r * finrank F (LinearMap.range g) := by
  have hm (x : LinearMap.range f) (i : Fin r) : T x.val i ∈ LinearMap.range g := by
    obtain ⟨v,hv⟩ := x.property
    exact ⟨T v i,by rw [← h, hv]⟩
  let p : LinearMap.range f →ₗ[F] (Fin r → LinearMap.range g) :=
    { toFun := fun x i => ⟨T x.val i,hm x i⟩
      map_add' := by
        intro x y
        funext i
        apply Subtype.ext
        change T (x.val + y.val) i = T x.val i + T y.val i
        rw [map_add, Pi.add_apply]
      map_smul' := by
        intro c x
        funext i
        apply Subtype.ext
        change T (c • x.val) i = c • T x.val i
        rw [map_smul, Pi.smul_apply] }
  have hi : Function.Injective p := by
    intro x y eq
    apply Subtype.ext
    apply T.injective
    funext i
    exact congrArg Subtype.val (congrFun eq i)
  have hs : Function.Surjective p := by
    intro y
    choose v hv using fun i => (y i).property
    refine ⟨⟨f (T.symm v),T.symm v,rfl⟩,?_⟩
    funext i
    apply Subtype.ext
    change T (f (T.symm v)) i = (y i).val
    rw [h,T.apply_symm_apply,hv]
  simpa [Module.finrank_pi_fintype] using (LinearEquiv.ofBijective p ⟨hi,hs⟩).finrank_eq

variable (F D V : Type*) [Field F] [Algebra ℚ F] [DivisionRing D] [Algebra ℚ D]
  [FiniteDimensional ℚ D] [AddCommGroup V] [Module ℚ V] [Module D V]
  [IsScalarTower ℚ D V] [FiniteDimensional ℚ V]

theorem regularLieMultiplicity
    (ρ : (F ⊗[ℚ] D) →ₗ[F] Module.End F (F ⊗[ℚ] V))
    (hρ : ∀ (a b : F) (d : D) (v : V),
      ρ (a ⊗ₜ[ℚ] d) (b ⊗ₜ[ℚ] v) = a • (b ⊗ₜ[ℚ] (d • v)))
    (z : F ⊗[ℚ] D) :
    finrank F (LinearMap.range (ρ z)) =
      finrank D V * finrank F (LinearMap.range (LinearMap.mul F _ z)) := by
  classical
  letI := Module.Finite.of_restrictScalars_finite ℚ D V
  let P := (Module.finBasis D V).equivFun
  let T := (tensorPower F (P.symm.restrictScalars ℚ)).symm
  have ht (b : F) (v : V) : T (b ⊗ₜ[ℚ] v) = fun i => b ⊗ₜ[ℚ] P v i := by
    apply T.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    change _ = tensorPower F (P.symm.restrictScalars ℚ) _
    rw [tensorPower_tmul F (P.symm.restrictScalars ℚ) b (P v)]
    change _ = b ⊗ₜ[ℚ] P.symm (P v)
    rw [P.symm_apply_apply]
  apply regularPiRank T
  intro x i
  change T (ρ z x) i = z * T x i
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,Pi.add_apply,add_mul,ha,hb]
  | tmul a d =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add,Pi.add_apply,mul_add,hu,hv]
    | tmul b v =>
      rw [hρ,map_smul,Pi.smul_apply,ht,ht,Algebra.TensorProduct.tmul_mul_tmul,
        TensorProduct.smul_tmul',smul_eq_mul,map_smul,Pi.smul_apply,smul_eq_mul]

end Q484.Curve
