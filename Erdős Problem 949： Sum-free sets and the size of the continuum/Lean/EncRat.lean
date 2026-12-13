import Finite949
import Erdos1127.Internal.Reals

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder

namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
  (F : CompleteOrderedFieldM M)

noncomputable def rat (q : ℚ) : M := (q : ElemM F).val
noncomputable def ratAdd (x y : M) : M := F.add ⬝ₘ opairM x y
noncomputable def ratMul (x y : M) : M := F.mul ⬝ₘ opairM x y

theorem def_ratAdd : DefFn2 M (ratAdd F) := ElemM.defFn2_addF F
theorem def_ratMul : DefFn2 M (ratMul F) := ElemM.defFn2_mulF F

theorem rat_add (q r : ℚ) : ratAdd F (rat F q) (rat F r) = rat F (q+r) := by
  unfold rat
  rw [Rat.cast_add]
  rfl

theorem rat_mul (q r : ℚ) : ratMul F (rat F q) (rat F r) = rat F (q*r) := by
  unfold rat
  rw [Rat.cast_mul]
  rfl

theorem rat_inj : Function.Injective (rat F) := by
  intro q r h
  have eq : (q : ElemM F) = r := ElemM.ext h
  exact_mod_cast eq

theorem natToF_cast (n : ℕ) :
    natToF F (natToM_mem_omegaM (M := M) n) = (n : ElemM F) := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact natToF_zero F
  | succ n ih =>
    rw [Nat.cast_succ, ← ih]
    exact natToF_succ F (natToM_mem_omegaM n)

theorem rat_mem (q : ℚ) : rat F q ∈ₘ ratSetM F := by
  have nz : natToM M q.den ≠ emptyM M := by
    have h : ∀ n : ℕ, n ≠ 0 → natToM M n ≠ emptyM M := by
      intro n hn
      cases n with
      | zero => exact (hn rfl).elim
      | succ n =>
        intro e
        have hmem : natToM M n ∈ₘ natToM M (n+1) := mem_succOrdM.mpr (Or.inl rfl)
        rw [e] at hmem
        exact notMem_emptyM _ hmem
    exact h _ q.den_ne_zero
  refine mem_ratSetM.mpr ⟨(q : ElemM F).mem,_,_,_,
    natToM_mem_omegaM q.num.toNat, natToM_mem_omegaM (-q.num).toNat,
    natToM_mem_omegaM q.den,nz,?_⟩
  change (q : ElemM F) = _
  rw [natToF_cast, natToF_cast, natToF_cast, Rat.cast_def]
  congr 1
  have h : q.num = (q.num.toNat : ℤ) - ((-q.num).toNat : ℤ) := by omega
  exact_mod_cast h

theorem rat_mem_iff (wf : WellFounded (L_ZFC.Mem (M := M))) (x : M) :
    x ∈ₘ ratSetM F ↔ ∃ q, rat F q = x := by
  constructor
  · intro h
    obtain ⟨hx,a,b,c,ha,hb,hc,_,eq⟩ := mem_ratSetM.mp h
    obtain ⟨n,rfl⟩ := standard_nat wf a ha
    obtain ⟨m,rfl⟩ := standard_nat wf b hb
    obtain ⟨k,rfl⟩ := standard_nat wf c hc
    rw [natToF_cast, natToF_cast, natToF_cast] at eq
    refine ⟨((n : ℚ) - m) / k,?_⟩
    unfold rat
    push_cast
    exact congrArg ElemM.val eq.symm
  · rintro ⟨q,rfl⟩
    exact rat_mem F q

theorem rat_range (wf : WellFounded (L_ZFC.Mem (M := M))) :
    Set.range (rat F) = members (ratSetM F) := by
  ext x
  exact (rat_mem_iff F wf x).symm

#print axioms rat_range
#print axioms rat_inj
#print axioms rat_add
#print axioms rat_mul
end E949.Enc
