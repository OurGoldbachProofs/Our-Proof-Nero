import WellFounded949
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem standard_nat (wf : WellFounded (L_ZFC.Mem (M := M))) (a : M)
    (ha : a ∈ₘ omegaM M) : ∃ n : ℕ, a = natToM M n := by
  have split : ∀ k : M, k ∈ₘ omegaM M → k = emptyM M ∨
      ∃ j : M, j ∈ₘ omegaM M ∧ k = succOrdM j := by
    have hd := (Def1.eq_const (emptyM M)).or (Def1.ex_of_def2
      ((Def2.of_def1_right (Def1.mem_const (omegaM M))).and
        (defFn1_succOrdM.swap.iff_of_equiv fun _ _ => eq_comm)))
    exact omegaM_ind hd (Or.inl rfl) (fun k hk _ => Or.inr ⟨k,hk,rfl⟩)
  induction a using wf.induction with
  | h a ih =>
    rcases split a ha with h|⟨k,hk,rfl⟩
    · exact ⟨0,h⟩
    obtain ⟨n,rfl⟩ := ih k (mem_succOrdM.mpr (Or.inl rfl)) hk
    exact ⟨n+1,rfl⟩

def members (A : M) := {x : M | x ∈ₘ A}

theorem finite_nat (M : Type*) [L_ZFC.Structure M] [M ⊨ ZFC] (n : ℕ) :
    (members (natToM M n)).Finite := by
  induction n with
  | zero =>
    have he : members (emptyM M) = ∅ := Set.eq_empty_of_forall_notMem fun x => notMem_emptyM x
    rw [natToM,he]; exact Set.finite_empty
  | succ n ih =>
    have he : members (natToM M (n+1)) = insert (natToM M n) (members (natToM M n)) := by
      ext x
      exact mem_succOrdM
    rw [he]; exact ih.insert _

theorem finite_realize {S : Set M} (hs : S.Finite) :
    ∃ A : M, IsFiniteM A ∧ members A = S := by
  induction S,hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨emptyM M,isFiniteM_empty,Set.eq_empty_of_forall_notMem fun x => notMem_emptyM x⟩
  | @insert x s _ _ ih =>
    obtain ⟨A,ha,rfl⟩ := ih
    refine ⟨insertM x A,isFiniteM_insert ha,?_⟩
    ext z
    exact mem_insertM

theorem finite_absolute (wf : WellFounded (L_ZFC.Mem (M := M))) (A : M) :
    IsFiniteM A ↔ (members A).Finite := by
  constructor
  · rintro ⟨k,hk,h⟩
    obtain ⟨n,rfl⟩ := standard_nat wf k hk
    obtain ⟨f,hf⟩ := cardEqM_symm h
    apply ((finite_nat M n).image (fun x => f ⬝ₘ x)).subset
    exact fun x hx => hf.2 x hx
  · intro h
    obtain ⟨B,hb,e⟩ := finite_realize h
    have he : B = A := extM fun z => Set.ext_iff.mp e z
    rwa [← he]
#print axioms finite_absolute
end E949
