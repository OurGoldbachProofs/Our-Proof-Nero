import Q484.Stopping.Equation
import Q484.Criterion.Stopping

namespace Q484.Stopping

variable {κ : Type*} [Fintype κ]

/-- The initial relations encode tensor symmetry. Each later stage adds
all integral forms meeting both of its thresholds. -/
def stageForms (S : Set (κ → ℤ)) (h : κ → ℂ) (H : ℕ → ℤ) (ε : ℕ → ℝ)
    (j : ℕ) : Set (κ → ℤ) :=
  {f | f ∈ S ∨ ∃ i < j, (∀ a, |f a| ≤ H i) ∧ ‖integralForm ℂ f h‖ < ε i}

noncomputable def equationSpace (K : Type*) [Field K] (F : Set (κ → ℤ)) : Submodule K (κ → K) :=
  ⨅ f : F, LinearMap.ker (integralForm K f.val)

theorem equationSpace_iff (K : Type*) [Field K] (F : Set (κ → ℤ)) (v : κ → K) :
    v ∈ equationSpace K F ↔ ∀ f ∈ F, integralForm K f v = 0 := by
  simp only [equationSpace, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]

theorem equationSpace_rat (F : Set (κ → ℤ)) (v : κ → ℚ) :
    v ∈ equationSpace ℚ F ↔ (fun i => (v i : ℂ)) ∈ equationSpace ℂ F := by
  simp only [equationSpace_iff, integralForm_rat_complex, Rat.cast_eq_zero]

theorem stage_desc (S : Set (κ → ℤ)) (h : κ → ℂ) (H : ℕ → ℤ) (ε : ℕ → ℝ)
    (K : Type*) [Field K] : Antitone (fun j => equationSpace K (stageForms S h H ε j)) := by
  intro i j hij v hv
  apply (equationSpace_iff _ _ _).mpr
  intro f hf
  apply (equationSpace_iff _ _ _).mp hv f
  rcases hf with hs | ⟨l,hl,hf⟩
  · exact Or.inl hs
  · exact Or.inr ⟨l,hl.trans_le hij,hf⟩

theorem stopped_equations (S : Set (κ → ℤ)) (h : κ → ℂ) (H : ℕ → ℤ) (ε : ℕ → ℝ)
    (u : ℕ) (hu : Fintype.card κ ≤ u)
    (ht : ∃ v ∈ equationSpace ℂ (stageForms S h H ε u), ‖h - v‖ < ‖h‖) :
    ∃ j < u, equationSpace ℂ (stageForms S h H ε (j+1)) =
        equationSpace ℂ (stageForms S h H ε j) ∧
      equationSpace ℚ (stageForms S h H ε (j+1)) =
        equationSpace ℚ (stageForms S h H ε j) ∧
      ∀ f : κ → ℤ, (∀ a, |f a| ≤ H j) → ‖integralForm ℂ f h‖ < ε j →
        ∀ v ∈ equationSpace ℂ (stageForms S h H ε j), integralForm ℂ f v = 0 := by
  let W := fun j => equationSpace ℂ (stageForms S h H ε j)
  have hdim : Module.finrank ℂ (W 0) ≤ u := by
    refine (W 0).finrank_le.trans ?_
    simpa using hu
  have hne : W u ≠ ⊥ := by
    intro he
    obtain ⟨v,hv,hlt⟩ := ht
    change v ∈ W u at hv
    rw [he, Submodule.mem_bot] at hv
    simpa [hv] using hlt
  obtain ⟨j,hj,he,_,_⟩ := Q484.Criterion.first_stopping_index W u hdim
    (fun i _ => stage_desc S h H ε ℂ (Nat.le_succ i)) hne
  unfold W at he
  refine ⟨j,hj,he,?_,?_⟩
  · ext v
    rw [equationSpace_rat, equationSpace_rat, he]
  · intro f hf heval v hv
    rw [← he] at hv
    exact (equationSpace_iff _ _ _).mp hv f (Or.inr ⟨j,Nat.lt_succ_self _,hf,heval⟩)

end Q484.Stopping

