import Q473Plus.Lie.ApproxForms
import Q473Plus.Lie.SyntaxSearch
namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas Q473Plus.Lie.Greenberg Greenberg.RawOps MvPolynomial

theorem effective_solve {σ : Type} [Fintype σ] [DecidableEq σ] [Encodable σ]
    {n m : ℕ} (a : Fin m → Option (Fin n) → Option (Fin n) → Formula ℤ σ)
    (f : Formula ℤ σ) (F : List (Formula ℤ σ)) (h : Solvable a f F)
    {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [Algebra ℤ_[p] E]
    [FaithfulSMul ℤ_[p] E] [Algebra ℚ_[p] E] [IsAlgClosed E] [Algebra.IsAlgebraic ℚ_[p] E]
    (ev : MvPolynomial σ ℤ →+* ℤ_[p]) (t : ℕ)
    (hf : ¬ (p : ℤ_[p])^(t+1) ∣ ev (poly id f))
    (hx : ∀ b ∈ F, (p : ℤ_[p])^(constant a f F h * (t+1)) ∣ ev (poly id b)) :
    let i := algebraMap ℤ_[p] (integralClosure ℤ_[p] E)
    ∃ s, 1 ≤ s ∧ s ≤ constant a f F h * (t+1) ∧
      ∃ y : Fin n → integralClosure ℤ_[p] E, ∀ j, (i p)^(12*s) ∣
        form (fun k l => poly id (a j k l)) (i.comp ev) ((i p)^s) y := by
  obtain ⟨u,hu,he⟩ := constant_spec a f F h
  dsimp only
  rw [← he]
  apply approximate_forms (algebraMap ℤ_[p] (integralClosure ℤ_[p] E))
    (integral_solve (K := ℚ_[p])) _ _ _ _ hu ev t hf
  intro b hb
  rw [he]
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  exact hx c hc

end Q473Plus.Lie.Grid
