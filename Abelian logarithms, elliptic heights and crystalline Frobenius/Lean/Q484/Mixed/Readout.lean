import Q484.Main.Level
import Q484.Mixed.Period

namespace Q484.Mixed
open Q484.Main Matrix

/-- Read the toric logarithms together with any fixed subtuple of the
abelian extension. The left index type may be empty. -/
theorem read_mixed_levels {K I J T : Type} [Field K] [CharZero K]
    [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    (F : Type) [Field F] [CharZero F] [Algebra F K]
    [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (x : I → K) (y : T → K) (j : J ↪ I) (n : ℚ) (hn : n ≠ 0)
    {τ : ℂ} (hτ : τ ≠ 0) (Ψ : Matrix I I ℂ) (b : I ⊕ T → ℂ)
    (levels : HasGridLevels (fun i => (n : K) * Sum.elim x y i)
      τ (τ • period (T := T) Ψ τ⁻¹) b) :
    AlgebraicIndependent F (Sum.elim (x ∘ j) y) := by
  let e : (J ⊕ T) ↪ (I ⊕ T) :=
    ⟨Sum.map j id, by
      intro a b h
      cases a <;> cases b <;> simp at h ⊢ <;> first | exact h | exact j.injective h⟩
  have h := (independent_of_levels F (Sum.elim x y) n hn e hτ levels).2.1
  have he : Sum.elim x y ∘ e = Sum.elim (x ∘ j) y := by
    funext i
    cases i <;> rfl
  rwa [he] at h

end Q484.Mixed


