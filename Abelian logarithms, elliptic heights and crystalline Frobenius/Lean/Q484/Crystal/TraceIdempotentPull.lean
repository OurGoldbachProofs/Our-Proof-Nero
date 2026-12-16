import Q484.Crystal.TraceIdempotentFiber

namespace Q484.Crystal
open scoped TensorProduct
variable {k R S T : Type*} [Field k] [CommRing R] [CommRing S] [CommRing T]
    [Algebra k R] [Algebra k S] [Algebra k T]
    (ε : R →ₐ[k] k) (β : R →ₐ[k] S) {e : R}

theorem trace_idempotent_pull_iff (he : ε e = 1) (act : ∀ r, e*r = ε r • e)
    (x : S →ₐ[k] T) :
    x (β e) = 1 ↔ x.comp β = (Algebra.ofId k T).comp ε := by
  constructor
  · intro h
    apply AlgHom.ext
    intro r
    have eq := congrArg (x.comp β) (act r)
    rw [map_mul,map_smul,AlgHom.comp_apply,h,one_mul,Algebra.smul_def,mul_one] at eq
    exact eq
  · intro h
    change (x.comp β) e = 1
    rw [h,AlgHom.comp_apply,he,map_one]

theorem trace_idempotent_pull_group (he : ε e = 1) (act : ∀ r, e*r = ε r • e)
    (η : S →ₐ[k] k) (i : R →ₐ[k] R) (j : S →ₐ[k] S)
    (d : R →ₐ[k] R ⊗[k] R) (D : S →ₐ[k] S ⊗[k] S)
    (counit : ∀ r, η (β r) = ε r)
    (inv : ∀ r, j (β r) = β (i r)) (invol : i (i e) = e)
    (inv_unit : ε (i e) = 1)
    (comul : D (β e) = Algebra.TensorProduct.map β β (d e))
    (mul_unit : Algebra.TensorProduct.lift ε ε (fun _ _ => mul_comm _ _) (d e) = 1) :
    η (β e) = 1 ∧ j (β e) = β e ∧ D (β e) * (β e ⊗ₜ[k] β e) = β e ⊗ₜ[k] β e := by
  have a := act (i e)
  rw [inv_unit,one_smul] at a
  have b := congrArg i a
  rw [map_mul,invol,mul_comm,a] at b
  refine ⟨(counit e).trans he,(inv e).trans (congrArg β b.symm),?_⟩
  let l := Algebra.TensorProduct.lift ε ε (fun _ _ => mul_comm _ _)
  have h (t : R ⊗[k] R) : Algebra.TensorProduct.map β β t * (β e ⊗ₜ[k] β e) =
      l t • (β e ⊗ₜ[k] β e) := by
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero,zero_mul,map_zero,zero_smul]
    | add x y hx hy => rw [map_add,add_mul,hx,hy,map_add,add_smul]
    | tmul x y =>
      change (β x ⊗ₜ[k] β y) * (β e ⊗ₜ[k] β e) = (ε x * ε y) • (β e ⊗ₜ[k] β e)
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_comm (β x),mul_comm (β y),
        ← map_mul,← map_mul,act,act,map_smul,map_smul,← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul,mul_smul]
  rw [comul,h]
  change l (d e) = 1 at mul_unit
  rw [mul_unit,one_smul]

theorem trace_idempotent_pull_subgroup (he : ε e = 1) (act : ∀ r, e*r = ε r • e)
    {G H : Type*} [AddGroup G] [AddGroup H] (φ : G →+ H)
    (pt : G → S →ₐ[k] T) (qt : H → R →ₐ[k] T) (inj : Function.Injective qt)
    (unit : qt 0 = (Algebra.ofId k T).comp ε)
    (comp : ∀ g, (pt g).comp β = qt (φ g)) :
    ∀ g, pt g (β e) = 1 ↔ g ∈ φ.ker := by
  intro g
  rw [trace_idempotent_pull_iff ε β he act,comp,← unit,inj.eq_iff]
  rfl

end Q484.Crystal
