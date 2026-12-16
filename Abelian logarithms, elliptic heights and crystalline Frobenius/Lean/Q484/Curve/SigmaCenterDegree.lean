import Q484.Curve.DivisionWedderburn
import Q484.Curve.SplitThreshold

namespace Q484.Curve
open Module
open scoped TensorProduct Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

private theorem sigma_simple_inj {R S : Type} [Ring R] [IsSimpleRing R] [Ring S]
    [Nontrivial S] (f : R →+* S) : Function.Injective f := by
  let I := TwoSidedIdeal.mk' {x : R | f x = 0} (map_zero f)
    (fun {x y} hx hy => by change f (x+y) = 0; rw [map_add,show f x = 0 from hx,show f y = 0 from hy,zero_add])
    (fun {x} hx => by change f (-x) = 0; rw [map_neg,show f x = 0 from hx,neg_zero])
    (fun {x y} hy => by change f (x*y) = 0; rw [map_mul,show f y = 0 from hy,mul_zero])
    (fun {x y} hx => by change f (x*y) = 0; rw [map_mul,show f x = 0 from hx,zero_mul])
  have hi (x) : x ∈ I ↔ f x = 0 := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  intro x y e
  by_contra ne
  have h := (hi 1).mp (IsSimpleRing.one_mem_of_ne_zero_mem I (sub_ne_zero.mpr ne)
    ((hi (x-y)).mpr (by rw [map_sub,e,sub_self])))
  exact one_ne_zero ((map_one f).symm.trans h)

private theorem sigma_matrix_le {F σ τ : Type} [Field F] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (t : τ)
    (e : (σ → Matrix (Fin n) (Fin n) F) ≃ₐ[F] (τ → Matrix (Fin m) (Fin m) F)) :
    n ^ 2 ≤ m ^ 2 := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero m := ⟨hm.ne'⟩
  let f : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin m) (Fin m) F :=
    { toFun := fun x => e (fun _ => x) t
      map_one' := congrFun (map_one e) t
      map_zero' := congrFun (map_zero e) t
      map_mul' := fun x y => congrFun (map_mul e (fun _ => x) (fun _ => y)) t
      map_add' := fun x y => congrFun (map_add e (fun _ => x) (fun _ => y)) t
      commutes' := fun x => congrFun (e.commutes x) t }
  have hi : Function.Injective f.toLinearMap := sigma_simple_inj f.toRingHom
  have h := LinearMap.finrank_le_finrank_of_injective hi
  have dim (r : ℕ) : finrank F (Matrix (Fin r) (Fin r) F) = r ^ 2 := by
    change finrank F (Fin r → Fin r → F) = _
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_pi,sq]
  rwa [dim,dim] at h

theorem sigma_split_square {F D σ τ : Type} [Field F] [Algebra ℚ F] [DivisionRing D]
    [Algebra ℚ D] [FiniteDimensional ℚ D] [Fintype σ] [Fintype τ] {n m : ℕ}
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (V : (F ⊗[ℚ] D) ≃ₐ[F] (τ → Matrix (Fin m) (Fin m) F)) :
    n ^ 2 = m ^ 2 := by
  have hw := (finrank_pos (R := ℚ) (M := D)).trans_eq (splitThresholdAlgebra W)
  have hv := (finrank_pos (R := ℚ) (M := D)).trans_eq (splitThresholdAlgebra V)
  have hs : 0 < Fintype.card σ := Nat.pos_of_ne_zero (by intro h; simp [h] at hw)
  have ht : 0 < Fintype.card τ := Nat.pos_of_ne_zero (by intro h; simp [h] at hv)
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp hs
  obtain ⟨t⟩ := Fintype.card_pos_iff.mp ht
  have hn' : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at hw)
  have hm' : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at hv)
  exact le_antisymm (sigma_matrix_le hn' hm' t (W.symm.trans V))
    (sigma_matrix_le hm' hn' s (V.symm.trans W))

theorem sigma_center_square (K : Type) {F D σ : Type} [Field F] [CharZero F] [IsAlgClosed F]
    [Field K] [CharZero K] [DivisionRing D] [Algebra ℚ D] [Algebra K D]
    [IsScalarTower ℚ K D] [FiniteDimensional ℚ K] [FiniteDimensional K D]
    [Algebra.IsCentral K D] [Fintype σ] {n : ℕ}
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F)) :
    n ^ 2 = finrank K D := by
  letI : FiniteDimensional ℚ D := Module.Finite.trans K D
  obtain ⟨m,hm,⟨V⟩⟩ := division_splitting F K D
  exact (sigma_split_square W V).trans hm

noncomputable section
variable {F D σ : Type} [Field F] [CharZero F] [IsAlgClosed F] [DivisionRing D]
  [Algebra ℚ D] [FiniteDimensional ℚ D] [Fintype σ] {n : ℕ}
local instance : Field (divisionCenter D) := divisionCenterField D
attribute [local instance] divisionCenterAlgebra
local instance : Module (divisionCenter D) D := (divisionCenterAlgebra D).toModule

theorem sigma_center_degree (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F)) :
    n ^ 2 = finrank (divisionCenter D) D := by
  letI := divisionCenter_tower D
  have dfin := divisionCenter_finite_over D (divisionCenter D)
  letI : CharZero (divisionCenter D) := charZero_of_injective_algebraMap
    (algebraMap ℚ (divisionCenter D)).injective
  have aux (K : Type) [Field K] [CharZero K] :
      ∀ [Algebra ℚ K] [Algebra K D] [IsScalarTower ℚ K D] [FiniteDimensional ℚ K]
        [FiniteDimensional K D] [Algebra.IsCentral K D], n ^ 2 = finrank K D := by
    let canonical : Algebra ℚ K := inferInstance
    intro hq hd ht hf hfd hc
    have eq : hq = canonical := Subsingleton.elim _ _
    subst hq
    exact sigma_center_square K W
  exact @aux (divisionCenter D) (divisionCenterField D) inferInstance
    (Subalgebra.center ℚ D).algebra (divisionCenterAlgebra D) (divisionCenter_tower D) (divisionCenter_finite D)
    dfin (divisionCenter_central D)

end
end Q484.Curve
