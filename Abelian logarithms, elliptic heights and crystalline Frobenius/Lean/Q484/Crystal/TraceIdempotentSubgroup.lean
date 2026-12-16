import Q484.Crystal.TraceIdempotentGroup
import Q484.Crystal.TraceIdempotentBranch

namespace Q484.Crystal
open scoped TensorProduct

variable (B : Type*) [CommRing B] {R : Type*} [CommRing R]

section
variable [Algebra B R]

theorem trace_branch_factor (e : R) {T : Type*} [CommRing T] [Algebra B T]
    (x : R →ₐ[B] T) :
    x e = 1 ↔ ∃! y : (R ⧸ Ideal.span ({1-e} : Set R)) →ₐ[B] T,
      y.comp (Ideal.Quotient.mkₐ B (Ideal.span ({1-e} : Set R))) = x := by
  let I := Ideal.span ({1-e} : Set R)
  constructor
  · intro hx
    have h : ∀ a ∈ I, x a = 0 := by
      intro a ha
      obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul,map_sub,map_one,hx,sub_self,zero_mul]
    refine ⟨Ideal.Quotient.liftₐ I x h, rfl, ?_⟩
    intro y hy
    apply AlgHom.ext
    intro a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact DFunLike.congr_fun hy b
  · rintro ⟨y,hy,_⟩
    have hz : Ideal.Quotient.mk I (1-e) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hx : x (1-e) = 0 := by
      rw [← hy]
      change y (Ideal.Quotient.mk I (1-e)) = 0
      rw [hz,map_zero]
    rw [map_sub,map_one,sub_eq_zero] at hx
    exact hx.symm

theorem trace_branch_mul (e : R) (Δ : R →ₐ[B] R ⊗[B] R)
    (hΔ : Δ e * (e ⊗ₜ[B] e) = e ⊗ₜ[B] e)
    {T : Type*} [CommRing T] [Algebra B T] (x y : R →ₐ[B] T)
    (hx : x e = 1) (hy : y e = 1) :
    Algebra.TensorProduct.lift x y (fun _ _ => mul_comm _ _) (Δ e) = 1 := by
  let z : R ⊗[B] R →ₐ[B] T := Algebra.TensorProduct.lift x y (fun _ _ => mul_comm _ _)
  have hz : z (e ⊗ₜ[B] e) = 1 := by
    change x e * y e = 1
    rw [hx,hy,one_mul]
  have h := congrArg z hΔ
  rw [map_mul,hz,mul_one] at h
  exact h

theorem trace_idempotent_subgroup [IsLocalRing B] [Module.Finite B R] [Module.Free B R]
    (e : R) (he : IsIdempotentElem e)
    (ε : R →ₐ[B] B) (S : R →ₐ[B] R) (Δ : R →ₐ[B] R ⊗[B] R)
    (hε : ε e = 1) (hS : S e = e) (hΔ : Δ e * (e ⊗ₜ[B] e) = e ⊗ₜ[B] e) :
    Module.Finite B (R ⧸ Ideal.span ({1-e} : Set R)) ∧
    Module.Free B (R ⧸ Ideal.span ({1-e} : Set R)) ∧
    ∀ (T : Type*) [CommRing T] [Algebra B T],
      algebraMap B T (ε e) = 1 ∧
      (∀ x : R →ₐ[B] T, x e = 1 → x (S e) = 1) ∧
      (∀ x y : R →ₐ[B] T, x e = 1 → y e = 1 →
        Algebra.TensorProduct.lift x y (fun _ _ => mul_comm _ _) (Δ e) = 1) ∧
      (∀ x : R →ₐ[B] T, x e = 1 ↔ ∃! y : (R ⧸ Ideal.span ({1-e} : Set R)) →ₐ[B] T,
        y.comp (Ideal.Quotient.mkₐ B (Ideal.span ({1-e} : Set R))) = x) := by
  have hc : IsIdempotentElem (1-e) := by
    rw [IsIdempotentElem]
    linear_combination he.eq
  obtain ⟨hf,hg⟩ := trace_idempotent_branch_free B (1-e) hc
  refine ⟨hf,hg,?_⟩
  intro T _ _
  exact ⟨by rw [hε,map_one],fun x hx => by rw [hS,hx],
    trace_branch_mul B e Δ hΔ,trace_branch_factor B e⟩

end

open WithConv

noncomputable def tracePointGroup [HopfAlgebra B R] (T : Type*) [CommRing T] [Algebra B T] :
    Group (WithConv (R →ₐ[B] T)) where
  inv f := toConv (f.ofConv.comp (HopfAlgebra.antipodeAlgHom B R))
  inv_mul_cancel f := by
    apply WithConv.ofConv_injective
    have h := AlgHom.comp_convMul_distrib f.ofConv
      (toConv (HopfAlgebra.antipodeAlgHom B R)) (toConv (AlgHom.id B R))
    rw [AlgHom.antipode_id_cancel] at h
    refine h.symm.trans ?_
    apply AlgHom.ext
    intro a
    exact f.ofConv.commutes (Bialgebra.counitAlgHom B R a)

attribute [local instance] tracePointGroup

noncomputable def traceHopfBranch [HopfAlgebra B R] (e : R)
    (hε : Bialgebra.counitAlgHom B R e = 1)
    (hS : HopfAlgebra.antipodeAlgHom B R e = e)
    (hΔ : Bialgebra.comulAlgHom B R e * (e ⊗ₜ[B] e) = e ⊗ₜ[B] e)
    (T : Type*) [CommRing T] [Algebra B T] :
    Subgroup (WithConv (R →ₐ[B] T)) where
  carrier := {x | x.ofConv e = 1}
  one_mem' := by
    change algebraMap B T (Bialgebra.counitAlgHom B R e) = 1
    rw [hε,map_one]
  inv_mem' := by
    intro x hx
    change x.ofConv (HopfAlgebra.antipodeAlgHom B R e) = 1
    rw [hS]
    exact hx
  mul_mem' := by
    intro x y hx hy
    change (x*y) e = 1
    rw [AlgHom.convMul_apply]
    exact trace_branch_mul B e (Bialgebra.comulAlgHom B R) hΔ x.ofConv y.ofConv hx hy

end Q484.Crystal

