import Q484.Crystal.TraceIdempotentGroup

namespace Q484.Crystal
open IsLocalRing
open scoped TensorProduct
universe u v

variable (B : Type u) [CommRing B] [IsLocalRing B]
    {R : Type v} [CommRing R] [Algebra B R]

theorem trace_branch_universal (e z : R) (he : IsIdempotentElem e)
    (h : ∀ (T : Type v) [CommRing T] [Algebra B T] [Algebra (ResidueField B) T]
      [IsScalarTower B (ResidueField B) T], ∀ x : R →ₐ[B] T, x e = 1 → x z = 1) :
    traceClosedMap B R (z * e) = traceClosedMap B R e := by
  let I := (maximalIdeal B).map (algebraMap B R)
  let J := I ⊔ Ideal.span ({e-1} : Set R)
  let q := Ideal.Quotient.mkₐ B J
  have hm (a : B) (ha : a ∈ maximalIdeal B) : algebraMap B (R ⧸ J) a = 0 := by
    rw [← q.commutes]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (show algebraMap B R a ∈ J from Ideal.mem_sup_left
        (Ideal.mem_map_of_mem (algebraMap B R) ha))
  let j : ResidueField B →+* (R ⧸ J) :=
    Ideal.Quotient.lift (maximalIdeal B) (algebraMap B (R ⧸ J)) hm
  letI := j.toAlgebra
  haveI : IsScalarTower B (ResidueField B) (R ⧸ J) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hq : q e = 1 := by
    apply sub_eq_zero.mp
    rw [← map_one q,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (show e-1 ∈ J from Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  have hz := h (R ⧸ J) q hq
  have hz' : z-1 ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (z-1) = 0
    rw [map_sub,map_one,hz,sub_self]
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp
    (show z-1 ∈ I ⊔ Ideal.span ({e-1} : Set R) from hz')
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hb
  apply sub_eq_zero.mp
  rw [← map_sub]
  have eq : z * e - e = a * e := by
    calc
      z * e - e = (z-1) * e := by ring
      _ = (a + (e-1)*c) * e := by rw [hab]
      _ = a * e := by linear_combination c * he.eq
  rw [eq]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right e ha)

theorem trace_inverse_branch_iff (e : R) (S : R →ₐ[B] R)
    (inv : S (S e) = e) {T : Type*} [CommRing T] [Algebra B T]
    (closed : ∀ x : R →ₐ[B] T, x e = 1 → x (S e) = 1)
    (x : R →ₐ[B] T) : x e = 1 ↔ x (S e) = 1 := by
  refine ⟨closed x,fun h => ?_⟩
  have hh : x (S (S e)) = 1 := closed (x.comp S) h
  rwa [inv] at hh

theorem trace_idempotent_group_fiber [Module.Finite B R] (e : R) (he : IsIdempotentElem e)
    (ε : R →ₐ[B] B) (S : R →ₐ[B] R) (Δ : R →ₐ[B] R ⊗[B] R)
    (hε : residue B (ε e) = 1)
    (hS : ∀ (T : Type v) [CommRing T] [Algebra B T] [Algebra (ResidueField B) T]
      [IsScalarTower B (ResidueField B) T], ∀ x : R →ₐ[B] T, x e = 1 ↔ x (S e) = 1)
    (hΔ : ∀ (T : Type v) [CommRing T] [Algebra B T] [Algebra (ResidueField B) T]
      [IsScalarTower B (ResidueField B) T], ∀ x y : R →ₐ[B] T, x e = 1 → y e = 1 →
        Algebra.TensorProduct.lift x y (fun _ _ => mul_comm _ _) (Δ e) = 1) :
    ε e = 1 ∧ S e = e ∧ Δ e * (e ⊗ₜ[B] e) = e ⊗ₜ[B] e := by
  apply trace_idempotent_group B e he ε S Δ
  · apply sub_eq_zero.mp
    rw [← map_one (traceClosedMap B B),← map_sub]
    have hm : ε e - 1 ∈ maximalIdeal B := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change residue B (ε e - 1) = 0
      rw [map_sub,map_one,hε,sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem (algebraMap B B) hm)
  · have h₁ := trace_branch_universal B e (S e) he
      (by intro T _ _ _ _ x; exact (hS T x).mp)
    have h₂ := trace_branch_universal B (S e) e (he.map S)
      (by intro T _ _ _ _ x; exact (hS T x).mpr)
    rw [mul_comm] at h₂
    exact h₂.symm.trans h₁
  · have ht : IsIdempotentElem (e ⊗ₜ[B] e) := by
      rw [IsIdempotentElem, Algebra.TensorProduct.tmul_mul_tmul, he.eq]
    apply trace_branch_universal B _ _ ht
    intro T _ _ _ _ z hz
    let x : R →ₐ[B] T := z.comp Algebra.TensorProduct.includeLeft
    let y : R →ₐ[B] T := z.comp Algebra.TensorProduct.includeRight
    have hx : x e = 1 := by
      have t : (e ⊗ₜ[B] (1:R)) * (e ⊗ₜ[B] e) = e ⊗ₜ[B] e := by
        rw [Algebra.TensorProduct.tmul_mul_tmul,he.eq,one_mul]
      have a := congrArg z t
      rw [map_mul,hz,mul_one] at a
      exact a
    have hy : y e = 1 := by
      have t : ((1:R) ⊗ₜ[B] e) * (e ⊗ₜ[B] e) = e ⊗ₜ[B] e := by
        rw [Algebra.TensorProduct.tmul_mul_tmul,he.eq,one_mul]
      have a := congrArg z t
      rw [map_mul,hz,mul_one] at a
      exact a
    have eq : Algebra.TensorProduct.lift x y (fun _ _ => mul_comm _ _) = z := by
      apply AlgHom.ext
      intro t
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero,map_zero]
      | add a b ha hb => rw [map_add,map_add,ha,hb]
      | tmul a b =>
        change z (a ⊗ₜ[B] (1:R)) * z ((1:R) ⊗ₜ[B] b) = z (a ⊗ₜ[B] b)
        rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [← eq]
    exact hΔ T x y hx hy

end Q484.Crystal



