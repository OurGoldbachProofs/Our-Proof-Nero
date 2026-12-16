import Mathlib

namespace Q484.Crystal

variable {M U : Type*} [Field M] [Field U] [Algebra M U] [Module.Finite M U]
  (H : Type*) [Group H] [Fintype H] [MulSemiringAction H U] [FaithfulSMul H U]
  [SMulCommClass H M U]

theorem trace_artin_kernel (degree : Module.finrank M U = Fintype.card H)
    (z : U) (fixed : ∀ a : H, a • z = z) :
    z ∈ Set.range (algebraMap M U) := by
  let E : IntermediateField M U := FixedPoints.intermediateField H
  have artin : Module.finrank E U = Fintype.card H := FixedPoints.finrank_eq_card H U
  have bot : E = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff]
    apply mul_right_cancel₀ (show Module.finrank E U ≠ 0 from Module.finrank_pos.ne')
    rw [Module.finrank_mul_finrank, one_mul, artin, degree]
  have hz : z ∈ E := fixed
  rw [bot] at hz
  exact hz

theorem trace_artin_factor {k D : Type*} [Field k] [Field D] [Algebra k M]
    [Algebra k U] [Algebra k D] [IsScalarTower k M U]
    (degree : Module.finrank M U = Fintype.card H)
    (pull : D →ₐ[k] U) (fixed : ∀ a : H, ∀ z : D, a • pull z = pull z) :
    ∃! φ : D →ₐ[k] M, ∀ z, algebraMap M U (φ z) = pull z := by
  choose g hg using fun z => trace_artin_kernel (M := M) H degree (pull z) (fun a => fixed a z)
  have inj := (algebraMap M U).injective
  let φ : D →ₐ[k] M :=
    { toFun := g
      map_zero' := inj (by rw [hg, map_zero, map_zero])
      map_one' := inj (by rw [hg, map_one, map_one])
      map_add' := fun x y => inj (by rw [hg, map_add, map_add, hg, hg])
      map_mul' := fun x y => inj (by rw [hg, map_mul, map_mul, hg, hg])
      commutes' := fun a => inj (by rw [hg, pull.commutes, ← IsScalarTower.algebraMap_apply]) }
  refine ⟨φ, hg, ?_⟩
  intro ψ hψ
  exact AlgHom.ext fun z => inj ((hψ z).trans (hg z).symm)

theorem trace_artin_separable_factor {k D : Type*} [Field k] [Field D] [Algebra k M]
    [Algebra k U] [Algebra k D] [IsScalarTower k M U] [Algebra.IsSeparable M U]
    (degree : Field.finSepDegree M U = Fintype.card H)
    (pull : D →ₐ[k] U) (fixed : ∀ a : H, ∀ z : D, a • pull z = pull z) :
    ∃! φ : D →ₐ[k] M, ∀ z, algebraMap M U (φ z) = pull z := by
  rw [Field.finSepDegree_eq_finrank_of_isSeparable] at degree
  exact trace_artin_factor H degree pull fixed

open Filter

theorem trace_artin_geometric_factor {k D P Q : Type*} [Field k] [Field D]
    [Algebra k M] [Algebra k U] [Algebra k D] [IsScalarTower k M U]
    [Algebra.IsSeparable M U] [AddGroup P] [AddGroup Q]
    (degree : Field.finSepDegree M U = Fintype.card H)
    (kernel : H → P) (φ : P →+ Q) (hk : ∀ a, φ (kernel a) = 0)
    (ev : U → P → k) (target : D → Q → k)
    (hinj : Function.Injective (fun z => (ev z : Germ (cofinite : Filter P) k)))
    (tr : ∀ a : H, ∀ z : U, ∀ᶠ q in cofinite, ev (a • z) q = ev z (q + kernel a))
    (pull : D →ₐ[k] U)
    (eval : ∀ z : D, ∀ᶠ q in cofinite, ev (pull z) q = target z (φ q)) :
    ∃! ψ : D →ₐ[k] M, ∀ z, algebraMap M U (ψ z) = pull z := by
  apply trace_artin_separable_factor H degree pull
  intro a z
  apply hinj
  apply Germ.coe_eq.mpr
  have inj : Function.Injective (fun q : P => q + kernel a) :=
    fun _ _ h => add_right_cancel h
  filter_upwards [tr a (pull z), eval z, inj.tendsto_cofinite.eventually (eval z)]
    with q ht he hs
  change ev (pull z) (q + kernel a) = target z (φ (q + kernel a)) at hs
  rw [ht, hs, map_add, hk, add_zero, he]

end Q484.Crystal
