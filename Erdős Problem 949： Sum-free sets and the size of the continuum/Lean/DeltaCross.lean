import CCC949
import PrepStrong
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

def CrossAbove (colour : M → M → M → Prop) (d r A B : M) :=
  ∀ x : M, x ∈ₘ (A \ₘ r) → ∀ y : M, y ∈ₘ (B \ₘ r) →
    ∃ c, c ∈ₘ succCardM (omegaM M) ∧ colour x y c ∧ d ∈ₘ c

theorem delta_cross {R : M} {colour : M → M → M → Prop} (strong : Prep.Strong R colour)
    {d : M} (hd : d ∈ₘ succCardM (omegaM M))
    (r J : M) (eq : CardEqM J (succCardM (omegaM M))) (f : M → M) (hf : DefFn1 M f)
    (sub : ∀ i, i ∈ₘ J → f i ⊆ₘ R)
    (fin : ∀ i, i ∈ₘ J → IsFiniteM (f i))
    (ds : ∀ i j, i ∈ₘ J → j ∈ₘ J → i ≠ j → (f i ∩ₘ f j) = r) :
    ∃ i j, i ∈ₘ J ∧ j ∈ₘ J ∧ i ≠ j ∧ CrossAbove colour d r (f i) (f j) := by
  obtain ⟨e,he⟩ := cardEqM_symm eq
  let κ := succCardM (omegaM M)
  have hκ := (succCardM_spec (omegaM_isCardinal (M := M)))
  have indices : ∀ i, i ∈ₘ κ → (e ⬝ₘ i) ∈ₘ J := fun i hi => appM_mem he.1.1 hi
  by_cases all : ∀ i, i ∈ₘ J → ∃ x, x ∈ₘ (f i \ₘ r)
  · let g := fun i => f (e ⬝ₘ i) \ₘ r
    have hg : DefFn1 M g := ((DefFn2.fix_left defFn2_appM e).comp hf).comp
      (DefFn2.fix_right defFn2_sdiffM r)
    have cod : ∀ i, i ∈ₘ κ → g i ∈ₘ powersetM R :=
      fun i hi => mem_powersetM.mpr (fun x hx => sub _ (indices _ hi) x (mem_sdiffM.mp hx).1)
    have sep : ∀ i, i ∈ₘ κ → ∀ j, j ∈ₘ κ → i ∈ₘ j → (e ⬝ₘ i) ≠ (e ⬝ₘ j) := by
      intro i hi j hj ij h
      exact mem_irreflM j ((he.1.2 i hi j hj h) ▸ ij)
    obtain ⟨i,hi,j,hj,ij,h⟩ := strong d hd _ (isFuncM_mkFuncM hg cod) (by
      intro i hi
      rw [appM_mkFuncM hg cod hi]
      exact ⟨all _ (indices i hi),isFiniteM_of_subM
        (fun x hx => (mem_sdiffM.mp hx).1) (fin _ (indices i hi))⟩) (by
      intro i hi j hj ij
      rw [appM_mkFuncM hg cod hi,appM_mkFuncM hg cod hj]
      intro x hx hy
      apply (mem_sdiffM.mp hx).2
      rw [← ds _ _ (indices i hi) (indices j hj) (sep i hi j hj ij)]
      exact mem_interM.mpr ⟨(mem_sdiffM.mp hx).1,(mem_sdiffM.mp hy).1⟩)
    rw [appM_mkFuncM hg cod hi,appM_mkFuncM hg cod hj] at h
    exact ⟨_,_,indices i hi,indices j hj,sep i hi j hj ij,h⟩
  · push Not at all
    obtain ⟨i,hi,empty⟩ := all
    have inc : omegaM M ⊆ₘ κ := hκ.1.1.1 _ hκ.2.2.1
    have z := inc _ mem_omegaM_zero
    have o := inc _ (mem_omegaM_succ mem_omegaM_zero)
    have diff : (e ⬝ₘ emptyM M) ≠ (e ⬝ₘ succOrdM (emptyM M)) := by
      intro h
      have h' := he.1.2 _ z _ o h
      exact notMem_emptyM _ (h'.symm ▸ (show emptyM M ∈ₘ succOrdM (emptyM M) from
        mem_succOrdM.mpr (.inl rfl)))
    obtain ⟨j,hj,ne⟩ : ∃ j, j ∈ₘ J ∧ i ≠ j := by
      by_cases h : i = (e ⬝ₘ emptyM M)
      · exact ⟨_,indices _ o,h.symm ▸ diff⟩
      · exact ⟨_,indices _ z,h⟩
    exact ⟨i,j,hi,hj,ne,fun x hx => (empty x hx).elim⟩
#print axioms delta_cross
end E949
