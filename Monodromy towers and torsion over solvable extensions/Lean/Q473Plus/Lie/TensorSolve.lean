import Q473Plus.Lie.Equations
namespace Q473Plus.Lie.Grid.Tensors
open Q473Plus.Effect.Atlas
variable {n r : ℕ} {σ : Type} (a : Tensors (Formula ℤ σ) n r)
    (f : Formula ℤ σ) (F : List (Formula ℤ σ))

def generic : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (χ : MvPolynomial σ ℤ →+* E),
    (∀ b ∈ F, χ (poly id b) = 0) → χ (poly id f) ≠ 0 →
      ∃ x P Q u, a.equations χ 1 (· = 0) x P Q u

theorem valid (h : a.generic f F) : SparseSolvable a.system f F := by
  intro E _ _ _ χ hF hf
  exact (a.equations_iff χ 1 (· = 0)).mpr (h E χ hF hf)

variable [Fintype σ] [DecidableEq σ] [Encodable σ] (h : a.generic f F)

def bound := sparseConstant a.system f F (a.valid f F h)

theorem solve {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [Algebra ℤ_[p] E]
    [FaithfulSMul ℤ_[p] E] [Algebra ℚ_[p] E] [IsAlgClosed E] [Algebra.IsAlgebraic ℚ_[p] E]
    (ev : MvPolynomial σ ℤ →+* ℤ_[p]) (t : ℕ)
    (hf : ¬ (p : ℤ_[p])^(t+1) ∣ ev (poly id f))
    (hx : ∀ b ∈ F, (p : ℤ_[p])^(a.bound f F h * (t+1)) ∣ ev (poly id b)) :
    let i := algebraMap ℤ_[p] (integralClosure ℤ_[p] E)
    ∃ s, 1 ≤ s ∧ s ≤ a.bound f F h * (t+1) ∧
      ∃ x P Q u, a.equations (i.comp ev) ((i p)^s) (fun z => (i p)^(12*s) ∣ z) x P Q u := by
  obtain ⟨s,hs,hb,hy⟩ := sparse_solve (E := E) a.system f F (a.valid f F h) ev t hf hx
  exact ⟨s,hs,hb,(a.equations_iff _ _ _).mp hy⟩

end Q473Plus.Lie.Grid.Tensors
