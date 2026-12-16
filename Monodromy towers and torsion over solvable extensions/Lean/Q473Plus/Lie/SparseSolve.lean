import Q473Plus.Lie.Rows
import Q473Plus.Lie.EffectiveSolve

namespace Q473Plus.Lie.Grid

open Q473Plus.Effect.Atlas Q473Plus.Lie.Greenberg Greenberg.RawOps

variable {σ : Type} {n m : ℕ}

theorem rowValue_flatten {R : Type*} [CommRing R] (l : Fin m → Row σ n)
    (ev : MvPolynomial σ ℤ →+* R) (q : R) (y : Fin n → R) :
    rowValue (List.ofFn l).flatten ev q y = ∑ i, rowValue (l i) ev q y := by
  induction m with
  | zero => simp [rowValue]
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, rowValue_append, Fin.sum_univ_succ, ih]

variable (a : Fin m → Row σ n) (f : Formula ℤ σ) (F : List (Formula ℤ σ))

def SparseSolvable : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (χ : MvPolynomial σ ℤ →+* E),
    (∀ b ∈ F, χ (poly id b) = 0) → χ (poly id f) ≠ 0 →
      ∃ y : Fin n → E, ∀ j, rowValue (a j) χ 1 y = 0

variable [Fintype σ] [DecidableEq σ] [Encodable σ]

theorem sparse_iff : SparseSolvable a f F ↔ Solvable (fun j => row (a j)) f F := by
  constructor
  · intro h E _ _ _ χ hz hf
    obtain ⟨y,hy⟩ := h E χ (fun b hb => hz _ (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨b,hb,rfl⟩))) hf
    exact ⟨y, fun j => (form_row (a j) χ 1 y).trans (hy j)⟩
  · intro h E _ _ _ χ hz hf
    have hall : ∀ z ∈ inputs (poly id) F, χ z = 0 := by
      intro z hmem
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      exact hz b hb
    obtain ⟨y,hy⟩ := h E χ hall hf
    exact ⟨y, fun j => (form_row (a j) χ 1 y).symm.trans (hy j)⟩

def sparseConstant (h : SparseSolvable a f F) : ℕ :=
  constant (fun j => row (a j)) f F ((sparse_iff a f F).mp h)

theorem sparse_solve (h : SparseSolvable a f F)
    {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [Algebra ℤ_[p] E]
    [FaithfulSMul ℤ_[p] E] [Algebra ℚ_[p] E] [IsAlgClosed E] [Algebra.IsAlgebraic ℚ_[p] E]
    (ev : MvPolynomial σ ℤ →+* ℤ_[p]) (t : ℕ)
    (hf : ¬ (p : ℤ_[p])^(t+1) ∣ ev (poly id f))
    (hx : ∀ b ∈ F, (p : ℤ_[p])^(sparseConstant a f F h * (t+1)) ∣ ev (poly id b)) :
    let i := algebraMap ℤ_[p] (integralClosure ℤ_[p] E)
    ∃ s, 1 ≤ s ∧ s ≤ sparseConstant a f F h * (t+1) ∧
      ∃ y : Fin n → integralClosure ℤ_[p] E, ∀ j,
        (i p)^(12*s) ∣ rowValue (a j) (i.comp ev) ((i p)^s) y := by
  obtain ⟨s,hs,hb,y,hy⟩ := effective_solve (E := E)
    (fun j => row (a j)) f F ((sparse_iff a f F).mp h) ev t hf hx
  refine ⟨s,hs,hb,y,fun j => ?_⟩
  rw [← form_row]
  exact hy j

end Q473Plus.Lie.Grid
