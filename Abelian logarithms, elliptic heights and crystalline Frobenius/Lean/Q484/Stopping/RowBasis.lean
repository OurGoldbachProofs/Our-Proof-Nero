import Q484.Stopping.Space

namespace Q484.Stopping

variable {κ : Type*} [Fintype κ]

/-- L1214. Choose a maximal independent family among the given integral
equations, retaining their original coefficient and evaluation bounds. -/
theorem rowBasis (F : Set (κ → ℤ)) :
    ∃ (n : ℕ) (f : Fin n → κ → ℤ), (∀ i, f i ∈ F) ∧
      LinearIndependent ℂ (fun i => integralForm ℂ (f i)) ∧
      Submodule.span ℂ (Set.range fun i => integralForm ℂ (f i)) =
        Submodule.span ℂ (integralForm ℂ '' F) := by
  classical
  let d := Module.finrank ℂ ((κ → ℂ) →ₗ[ℂ] ℂ)
  let P : ℕ → Prop := fun n => ∃ f : Fin n → κ → ℤ, (∀ i, f i ∈ F) ∧
    LinearIndependent ℂ (fun i => integralForm ℂ (f i))
  have h0 : P 0 := ⟨Fin.elim0, fun i => Fin.elim0 i, linearIndependent_empty_type⟩
  let n := Nat.findGreatest P d
  have hn : P n := Nat.findGreatest_spec (Nat.zero_le d) h0
  obtain ⟨f,hf,hi⟩ := hn
  refine ⟨n, f, hf, hi, le_antisymm (Submodule.span_mono ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨f i, hf i, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    by_contra hg'
    have he : (fun i => integralForm ℂ (Fin.cons (α := fun _ : Fin (n + 1) => κ → ℤ) g f i)) =
        Fin.cons (α := fun _ : Fin (n + 1) => (κ → ℂ) →ₗ[ℂ] ℂ) (integralForm ℂ g) (fun i => integralForm ℂ (f i)) := by
      funext i
      cases i using Fin.cases <;> simp
    have hj : LinearIndependent ℂ (fun i => integralForm ℂ (Fin.cons (α := fun _ : Fin (n + 1) => κ → ℤ) g f i)) := by
      rw [he]
      exact hi.finCons hg'
    have hd : n + 1 ≤ d := by simpa [d] using hj.fintype_card_le_finrank
    have hp : P (n + 1) := by
      refine ⟨Fin.cons (α := fun _ : Fin (n + 1) => κ → ℤ) g f, ?_, hj⟩
      intro i
      cases i using Fin.cases with
      | zero => simpa using hg
      | succ j => simpa using hf j
    exact (Nat.not_succ_le_self n) (Nat.le_findGreatest hd hp)

/-- The selected rows impose exactly the original equations. -/
theorem rowBasis_equationSpace {F : Set (κ → ℤ)} {n : ℕ} {f : Fin n → κ → ℤ}
    (he : Submodule.span ℂ (Set.range fun i => integralForm ℂ (f i)) =
        Submodule.span ℂ (integralForm ℂ '' F)) (v : κ → ℂ) :
    v ∈ equationSpace ℂ F ↔ ∀ i, integralForm ℂ (f i) v = 0 := by
  let E : ((κ → ℂ) →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ := LinearMap.applyₗ v
  have h : (Submodule.span ℂ (integralForm ℂ '' F) ≤ LinearMap.ker E) ↔
      (Submodule.span ℂ (Set.range fun i => integralForm ℂ (f i)) ≤ LinearMap.ker E) := by
    rw [he]
  rw [equationSpace_iff]
  rw [Submodule.span_le, Submodule.span_le] at h
  constructor
  · intro hv i
    refine h.mp ?_ (Set.mem_range_self i)
    rintro _ ⟨g,hg,rfl⟩
    exact hv g hg
  · intro hv g hg
    refine h.mpr ?_ (show integralForm ℂ g ∈ integralForm ℂ '' F from ⟨g,hg,rfl⟩)
    rintro _ ⟨i,rfl⟩
    exact hv i

end Q484.Stopping

