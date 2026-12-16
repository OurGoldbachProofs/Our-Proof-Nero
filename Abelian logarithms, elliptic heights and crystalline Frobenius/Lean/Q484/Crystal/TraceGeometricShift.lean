import Q484.Crystal.TraceChooseDual

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
universe u
set_option maxHeartbeats 1200000

theorem trace_geometric_shift {k : Type u} [Field k] {R : Type*} [Ring R]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (α : R) (t n : ℤ) (quadratic : α^2 - (t : R)*α + (n : R) = 0)
    (disc : t^2 < 4*n) (nonScalar : ∀ z : ℤ, α ≠ (z : R))
    {X : Scheme.{u}} (b : X ⟶ Spec (.of k)) (O : Spec (.of k) ⟶ X)
    (ρ : R → (X ⟶ X)) (one : ρ 1 = 𝟙 X)
    (comp : ∀ r s, ρ (r*s) = ρ s ≫ ρ r)
    (v : k → (Spec (.of (DualNumber k)) ⟶ X)) (inj : Function.Injective v)
    (zero : v 0 = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ≫ O)
    (cover : ∀ P : Spec (.of (DualNumber k)) ⟶ X,
      P ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) →
      Spec.map (CommRingCat.ofHom (traceDualBase k)) ≫ P = O → ∃ x, v x = P)
    (linear : ∀ r, ∃ a : k, ∀ x, v x ≫ ρ r = v (a*x))
    (add : ∀ r s x y, v 1 ≫ ρ r = v x → v 1 ≫ ρ s = v y →
      v 1 ≫ ρ (r+s) = v (x+y)) :
    ∃ m : ℤ, 0 < m^2+t*m+n ∧ (∀ z : ℤ, z^2 ≠ m^2+t*m+n) ∧
      (∀ z : ℤ, α+(m : R) ≠ (z : R)) ∧
      ρ (α+(m : R)) ≫ ρ ((t : R)-α+(m : R)) = ρ ((m^2+t*m+n : ℤ) : R) ∧
      ∀ P : Spec (.of (DualNumber k)) ⟶ X,
        P ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) →
        Spec.map (CommRingCat.ofHom (traceDualBase k)) ≫ P = O →
        P ≫ ρ ((t : R)-α+(m : R)) = P ≫ b ≫ O → P = P ≫ b ≫ O := by
  choose a ha using linear
  have eval (r : R) : v 1 ≫ ρ r = v (a r) := by rw [ha,mul_one]
  have plus (r s : R) : a (r+s) = a r + a s :=
    inj ((eval _).symm.trans (add r s _ _ (eval r) (eval s)))
  let τ : R →+* k := {
    toFun := a
    map_zero' := by
      have h := plus 0 0
      rw [zero_add] at h
      exact add_left_cancel (h.symm.trans (add_zero (a 0)).symm)
    map_add' := plus
    map_one' := by apply inj; rw [← eval,one,Category.comp_id]
    map_mul' := by
      intro r s
      apply inj
      rw [← eval,comp,← Category.assoc,eval,ha] }
  obtain ⟨m,hpos,hsq,hns,hδ,hprod⟩ :=
    trace_choose_dual p τ α t n quadratic disc nonScalar
  refine ⟨m,hpos,hsq,hns,by rw [← comp,hprod],?_⟩
  intro P hb hp he
  obtain ⟨x,rfl⟩ := cover P hb hp
  rw [← Category.assoc,hb,← zero,ha] at he
  have hx : x = 0 := (mul_eq_zero.mp (inj he)).resolve_left hδ
  rw [← Category.assoc,hb,hx,zero]

end Q484.Crystal

