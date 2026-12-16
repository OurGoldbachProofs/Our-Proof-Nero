import Q473Plus.Effect.ChartDegree
import Q473Plus.Effect.BasicCharts

namespace Q473Plus.Effect.Atlas.Formula
open MvPolynomial

theorem bound_by_syntax {R : Type} {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {k m d : ℕ} {Y Γ : Type*} [Finite Γ] (n : Fin k → ℕ)
    (c : R → F) (one : R) (hone : c one = 1)
    (eqs : ∀ i, List (Formula R (Fin (n i)))) (f : ∀ i, Formula R (Fin (n i)))
    (idx : Y → Fin k) (x : ∀ y, Fin (n (idx y)) → Ω)
    (separate : Function.Injective (fun y => (⟨idx y, x y⟩ : Σ i, Fin (n i) → Ω)))
    (hx : ∀ y, ∀ a ∈ eqs (idx y), aeval (x y) (poly c a) = 0)
    (hf : ∀ y, aeval (x y) (poly c (f (idx y))) ≠ 0)
    (e : ℕ) (he : e ≤ d)
    (ρ : Γ → Fin (2*m) → Fin (2*m) → ZMod (level m)) (hρ : Function.Injective ρ)
    (count : ∀ i σ, e * Nat.card Γ ≤ σ → Fintype.card (Option (Fin (n i))) ≤ σ →
      (∀ p ∈ inverseChart (poly c '' {a | a ∈ eqs i}) (poly c (f i)), p.totalDegree ≤ σ) →
      (closedPoints (Ω := Ω) (poly c '' {a | a ∈ eqs i}) (poly c (f i))).encard ≤
        (ack 23 (σ+1) : ℕ)) :
    Finite Y ∧ Nat.card Y ≤ atlasCount (fun i => chart one (eqs i) (f i)) m d := by
  refine level_points_of_basic_charts (fun i => chart one (eqs i) (f i))
    (fun i => poly c '' {a | a ∈ eqs i}) (fun i => poly c (f i))
    idx x separate ?_ hf e he ρ hρ ?_
  · rintro y _ ⟨a,ha,rfl⟩
    exact hx y a ha
  · intro i σ heσ hdim hdeg
    apply count i σ heσ
    · simpa [chart] using hdim
    · intro p hp
      exact (chart_degree c one hone (eqs i) (f i) p hp).trans hdeg

end Q473Plus.Effect.Atlas.Formula
