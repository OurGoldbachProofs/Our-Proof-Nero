import Q484.Crystal.TraceIdempotentSubgroup

namespace Q484.Crystal
open scoped TensorProduct

universe u
variable (B : Type u) [CommRing B] {R : Type u} [CommRing R] [Algebra B R]

theorem trace_branch_ops (e : R) (ε : R →ₐ[B] B) (S : R →ₐ[B] R)
    (Δ : R →ₐ[B] R ⊗[B] R)
    (points : ∀ (T : Type u) [CommRing T] [Algebra B T],
      algebraMap B T (ε e) = 1 ∧
      (∀ x : R →ₐ[B] T, x e = 1 → x (S e) = 1) ∧
      (∀ x y : R →ₐ[B] T, x e = 1 → y e = 1 →
        Algebra.TensorProduct.lift x y (fun _ _ => mul_comm _ _) (Δ e) = 1) ∧
      (∀ x : R →ₐ[B] T, x e = 1 ↔ ∃! y : (R ⧸ Ideal.span ({1-e} : Set R)) →ₐ[B] T,
        y.comp (Ideal.Quotient.mkₐ B (Ideal.span ({1-e} : Set R))) = x)) :
    let Q := R ⧸ Ideal.span ({1-e} : Set R)
    let q := Ideal.Quotient.mkₐ B (Ideal.span ({1-e} : Set R))
    ∃ (ε' : Q →ₐ[B] B) (S' : Q →ₐ[B] Q) (Δ' : Q →ₐ[B] Q ⊗[B] Q),
      ε'.comp q = ε ∧ S'.comp q = q.comp S ∧
      Δ'.comp q = (Algebra.TensorProduct.map q q).comp Δ := by
  intro Q q
  have hq : q e = 1 := by
    have hz : q (1-e) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))
    rw [map_sub,map_one,sub_eq_zero] at hz
    exact hz.symm
  have hε : ε e = 1 := (points B).1
  obtain ⟨ε',hε',_⟩ := ((points B).2.2.2 ε).mp hε
  obtain ⟨S',hS',_⟩ := ((points Q).2.2.2 (q.comp S)).mp ((points Q).2.1 q hq)
  let l : Q →ₐ[B] Q ⊗[B] Q := Algebra.TensorProduct.includeLeft
  let r : Q →ₐ[B] Q ⊗[B] Q := Algebra.TensorProduct.includeRight
  have hl : (l.comp q) e = 1 := by rw [AlgHom.comp_apply,hq,map_one]
  have hr : (r.comp q) e = 1 := by rw [AlgHom.comp_apply,hq,map_one]
  have hΔ := (points (Q ⊗[B] Q)).2.2.1 (l.comp q) (r.comp q) hl hr
  have eq : Algebra.TensorProduct.lift (l.comp q) (r.comp q) (fun _ _ => mul_comm _ _) =
      Algebra.TensorProduct.map q q := by
    apply AlgHom.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | tmul a b =>
      change (q a ⊗ₜ[B] (1:Q)) * ((1:Q) ⊗ₜ[B] q b) = q a ⊗ₜ[B] q b
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  rw [eq] at hΔ
  obtain ⟨Δ',hΔ',_⟩ := ((points (Q ⊗[B] Q)).2.2.2
    ((Algebra.TensorProduct.map q q).comp Δ)).mp hΔ
  exact ⟨ε',S',Δ',hε',hS',hΔ'⟩

end Q484.Crystal
