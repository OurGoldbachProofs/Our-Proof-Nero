import Q484.Stopping.Space

namespace Q484.Stopping

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def symmetryForms (ι : Type*) [DecidableEq ι] (k : ℕ) : Set ((Fin k → ι) → ℤ) :=
  {f | ∃ (x : Fin k → ι) (σ : Equiv.Perm (Fin k)),
    f = Pi.single x 1 - Pi.single (x ∘ σ) 1}

theorem equality_form {κ : Type*} [Fintype κ] [DecidableEq κ]
    (K : Type*) [Field K] (x y : κ) (v : κ → K) :
    integralForm K (Pi.single x 1 - Pi.single y 1) v = v x - v y := by
  simp [integralForm_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul]

theorem symmetric_stage_zero (K : Type*) [Field K] (k : ℕ)
    (h : (Fin k → ι) → ℂ) (H : ℕ → ℤ) (ε : ℕ → ℝ) (v : (Fin k → ι) → K) :
    v ∈ equationSpace K (stageForms (symmetryForms ι k) h H ε 0) ↔
      ∀ x : Fin k → ι, ∀ σ : Equiv.Perm (Fin k), v x = v (x ∘ σ) := by
  rw [equationSpace_iff]
  constructor
  · intro hv x σ
    have he := hv _ (Or.inl ⟨x,σ,rfl⟩)
    rwa [equality_form, sub_eq_zero] at he
  · intro hv f hf
    rcases hf with ⟨x,σ,rfl⟩ | ⟨i,hi,_⟩
    · rw [equality_form, hv x σ, sub_self]
    · exact (Nat.not_lt_zero _ hi).elim

theorem pure_symmetric (K : Type*) [Field K] (k : ℕ)
    (h : (Fin k → ι) → ℂ) (H : ℕ → ℤ) (ε : ℕ → ℝ) (w : ι → K) :
    (fun x => ∏ i : Fin k, w (x i)) ∈
      equationSpace K (stageForms (symmetryForms ι k) h H ε 0) := by
  apply (symmetric_stage_zero _ _ _ _ _ _).mpr
  intro x σ
  exact (Equiv.prod_comp σ (fun i => w (x i))).symm

end Q484.Stopping
