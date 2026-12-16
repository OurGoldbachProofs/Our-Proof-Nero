import Q484.Crystal.NormChoice
import Q484.Crystal.TraceKernelDualPoint

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal

theorem trace_tangent_shift {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (t n : ℤ) (x y : k) (ht : x+y = (t : k)) (hn : x*y = (n : k))
    (h : t^2 < 4*n) :
    ∃ m : ℤ, 0 < m^2+t*m+n ∧ (∀ b : ℤ, b^2 ≠ m^2+t*m+n) ∧ y+(m : k) ≠ 0 := by
  obtain ⟨m,hm,hs,e⟩ := norm_choice p t n x y ht hn h
  refine ⟨m,hm,hs,?_⟩
  rcases e with e|⟨_,_,e⟩
  · intro eq
    apply e
    push_cast
    rw [← ht,← hn]
    linear_combination (x + (m : k)) * eq
  · rw [e]
    exact one_ne_zero

universe u
theorem trace_tangent_choice {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (t n : ℤ) (x y : k) (ht : x+y = (t : k)) (hn : x*y = (n : k))
    (h : t^2 < 4*n)
    {X : Scheme.{u}} (b : X ⟶ Spec (.of k)) (O : Spec (.of k) ⟶ X)
    (δ : ℤ → (X ⟶ X))
    (coord : (Spec (.of (DualNumber k)) ⟶ X) → k)
    (detect : ∀ P : Spec (.of (DualNumber k)) ⟶ X, P ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) →
      Spec.map (CommRingCat.ofHom (traceDualBase k)) ≫ P = O →
      (coord P = 0 ↔ P = P ≫ b ≫ O))
    (origin : ∀ P : Spec (.of (DualNumber k)) ⟶ X, coord (P ≫ b ≫ O) = 0)
    (action : ∀ m (P : Spec (.of (DualNumber k)) ⟶ X), P ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) →
      Spec.map (CommRingCat.ofHom (traceDualBase k)) ≫ P = O →
      coord (P ≫ δ m) = (y + (m : k)) * coord P) :
    ∃ m : ℤ, 0 < m^2+t*m+n ∧ (∀ b : ℤ, b^2 ≠ m^2+t*m+n) ∧
      ∀ P : Spec (.of (DualNumber k)) ⟶ X, P ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) →
        Spec.map (CommRingCat.ofHom (traceDualBase k)) ≫ P = O →
        P ≫ δ m = P ≫ b ≫ O → P = P ≫ b ≫ O := by
  obtain ⟨m,hm,hs,hy⟩ := trace_tangent_shift p t n x y ht hn h
  refine ⟨m,hm,hs,?_⟩
  intro P hb hp eq
  apply (detect P hb hp).mp
  have z := action m P hb hp
  rw [eq,origin] at z
  exact (mul_eq_zero.mp z.symm).resolve_left hy

end Q484.Crystal
