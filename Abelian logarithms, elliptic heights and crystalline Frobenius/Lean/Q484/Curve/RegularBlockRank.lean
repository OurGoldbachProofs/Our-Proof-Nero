import Q484.Curve.MatrixLieUnits

namespace Q484.Curve
open Module
open scoped TensorProduct

set_option maxHeartbeats 950000 in
theorem regularLieUnitRank {F D σ : Type} [Field F] [CharZero F] [DivisionRing D] [Algebra ℚ D]
    {n : ℕ}
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F)) (s : σ) (o : Fin n) :
    finrank F (LinearMap.range (LinearMap.mul F (F ⊗[ℚ] D)
      (W.symm (lieUnit s o o)))) = n := by
  classical
  let e := W.symm (lieUnit s o o)
  let T := LinearMap.mul F (F ⊗[ℚ] D) e
  let row : LinearMap.range T →ₗ[F] (Fin n → F) :=
    { toFun := fun x => W x.val s o
      map_add' := by intro x y; ext j; simp
      map_smul' := by intro a x; ext j; simp }
  have coord (x : F ⊗[ℚ] D) (t : σ) (i j : Fin n) :
      W (T x) t i j = if t = s ∧ i = o then W x s o j else 0 := by
    change W (e * x) t i j = _
    rw [map_mul,Pi.mul_apply,show W e = _ from W.apply_symm_apply _]
    by_cases h : t = s
    · subst t
      by_cases hi : i = o
      · subst i
        simp [Matrix.mul_apply,lieUnit]
      · simp [Matrix.mul_apply,lieUnit,hi,Ne.symm hi]
    · simp [lieUnit,Matrix.mul_apply,h]
  have inj : Function.Injective row := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ h
    change W (T x) s o = W (T y) s o at h
    apply Subtype.ext
    apply W.injective
    funext t
    ext i j
    change W (T x) t i j = W (T y) t i j
    have hj := congrFun h j
    simp [coord] at hj
    rw [coord,coord,hj]
  have sur : Function.Surjective row := by
    intro v
    let x := W.symm (fun _ => Matrix.of fun _ j => v j)
    refine ⟨⟨T x,x,rfl⟩,?_⟩
    funext j
    change W (T x) s o j = v j
    simp [coord,x]
  rw [(LinearEquiv.ofBijective row ⟨inj,sur⟩).finrank_eq,Module.finrank_pi,Fintype.card_fin]

theorem regularBlockRank {F D σ : Type} [Field F] [CharZero F] [DivisionRing D] [Algebra ℚ D]
    [DecidableEq σ] {n : ℕ} [NeZero n]
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F)) (s : σ) :
    finrank F (LinearMap.range (LinearMap.mul F (F ⊗[ℚ] D)
      (W.symm (Pi.single s (Matrix.single 0 0 1))))) = n := by
  have he : (Pi.single s (Matrix.single (0 : Fin n) (0 : Fin n) (1 : F))) = lieUnit s 0 0 := by
    funext t
    ext i j
    by_cases ht : t = s
    · subst t
      simp [lieUnit, Matrix.single_apply,eq_comm]
    · simp [lieUnit,Pi.single_eq_of_ne ht,ht]
  rw [he]
  exact regularLieUnitRank W s 0

end Q484.Curve


