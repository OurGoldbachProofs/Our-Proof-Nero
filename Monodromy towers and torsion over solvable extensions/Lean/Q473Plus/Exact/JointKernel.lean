import Mathlib

namespace Q473Plus.Exact
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def invariantSet (S : Set (Module.End K V)) (W : Submodule K V) : Prop :=
  ∀ a ∈ S, ∀ v ∈ W, a v ∈ W

theorem jointKernel (S : Set (Module.End K V)) (W : Submodule K V)
    (nonzero : W ≠ ⊥) (stable : invariantSet S W)
    (nil : ∀ a ∈ S, IsNilpotent a) (comm : ∀ a ∈ S, ∀ b ∈ S, a*b = b*a) :
    ∃ x ∈ W, x ≠ 0 ∧ ∀ a ∈ S, a x = 0 := by
  let P := fun T : Submodule K V => T ≤ W ∧ T ≠ ⊥ ∧ invariantSet S T
  obtain ⟨T,⟨le,ne,inv⟩,minimal⟩ :=
    exists_minimal_of_wellFoundedLT P ⟨W,le_rfl,nonzero,stable⟩
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  refine ⟨x,le hx,nx,?_⟩
  intro a ha
  have nontrivial : T ⊓ LinearMap.ker a ≠ ⊥ := by
    intro eq
    have notZero (n : ℕ) : (a^n) x ∈ T ∧ (a^n) x ≠ 0 := by
      induction n with
      | zero => simpa using And.intro hx nx
      | succ n ih =>
        rw [pow_succ',mul_apply_eq_comp]
        refine ⟨inv a ha _ ih.1,fun h => ih.2 ?_⟩
        have mem : (a^n) x ∈ T ⊓ LinearMap.ker a := ⟨ih.1,h⟩
        rw [eq] at mem
        exact mem
    obtain ⟨n,hn⟩ := nil a ha
    exact (notZero n).2 (by rw [hn]; rfl)
  have st : invariantSet S (T ⊓ LinearMap.ker a) := by
    intro b hb v hv
    refine ⟨inv b hb v hv.1,?_⟩
    change (a*b) v = 0
    rw [comm a ha b hb,mul_apply_eq_comp,show a v = 0 from hv.2,map_zero]
  have h : T ≤ T ⊓ LinearMap.ker a :=
    minimal ⟨inf_le_left.trans le,nontrivial,st⟩ inf_le_left
  exact (h hx).2

end Q473Plus.Exact
