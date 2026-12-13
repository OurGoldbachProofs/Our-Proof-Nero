import StrongBad
import PrepMasterSucc

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
    (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)

theorem strong_realize (τ : PName ℙ) (κ d : M)
    (g : ForcingExt ℙ hG → ForcingExt ℙ hG → ForcingExt ℙ hG)
    (hω : embedG ℙ hG (succCardM (omegaM M)) = succCardM (omegaM (ForcingExt ℙ hG)))
    (hf : IsFuncM (mkExt ℙ hG τ) (succCardM (omegaM (ForcingExt ℙ hG))) (powersetM (embedG ℙ hG κ)))
    (hd : d ∈ₘ succCardM (omegaM M))
    (symm : ∀ x y, g x y = g y x)
    {t : M} (ht : t ∈ G) (bad : BadPair ℙ τ κ d t)
    (edges : ∀ i j c, edge (edgeCode (fstM t)) i j c →
      g (embedG ℙ hG i) (embedG ℙ hG j) = embedG ℙ hG c) :
    ∃ i, i ∈ₘ succCardM (omegaM (ForcingExt ℙ hG)) ∧
      ∃ j, j ∈ₘ succCardM (omegaM (ForcingExt ℙ hG)) ∧ i ∈ₘ j ∧
      ∀ x, x ∈ₘ (mkExt ℙ hG τ ⬝ₘ i) → ∀ y, y ∈ₘ (mkExt ℙ hG τ ⬝ₘ j) →
        ∃ c, c ∈ₘ succCardM (omegaM (ForcingExt ℙ hG)) ∧ g x y = c ∧ embedG ℙ hG d ∈ₘ c := by
  obtain ⟨i,B,j,C,hi,hj,_,_,⟨a,ha⟩,_,bi,cj,cross⟩ := bad
  have value : ∀ k A, chosen ℙ τ t (opairM k A) →
      (mkExt ℙ hG τ ⬝ₘ embedG ℙ hG k) = embedG ℙ hG A := by
    intro k A h
    apply appM_eq_of_mem hf
    rw [← embedG_opairM]
    exact (mkExt_mem_iff ℙ hG ⟨checkM ℙ (opairM k A),isPName_checkM ℙ _⟩ τ).mpr ⟨t,ht,h⟩
  have left := value _ _ bi
  have right := value _ _ cj
  have lift : ∀ k, k ∈ₘ succCardM (omegaM M) →
      embedG ℙ hG k ∈ₘ succCardM (omegaM (ForcingExt ℙ hG)) := by
    intro k hk
    rw [← hω]
    exact (embedG_mem_iff ℙ hG).mpr hk
  have col : ∀ x, x ∈ₘ (mkExt ℙ hG τ ⬝ₘ embedG ℙ hG i) →
      ∀ y, y ∈ₘ (mkExt ℙ hG τ ⬝ₘ embedG ℙ hG j) →
        g x y = embedG ℙ hG (succOrdM d) := by
    rw [left,right]
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := (mem_embedG_iff ℙ hG _ _).mp hx
    obtain ⟨v,hv,rfl⟩ := (mem_embedG_iff ℙ hG _ _).mp hy
    exact edges _ _ _ (cross u hu v hv).2
  have next := lift (succOrdM d) (Level.next_mem ⟨d,hd⟩)
  have up : embedG ℙ hG d ∈ₘ embedG ℙ hG (succOrdM d) := (embedG_mem_iff ℙ hG).mpr (mem_succOrdM.mpr (.inl rfl))
  have ord := (succCardM_spec (M := M) omegaM_isCardinal).1.1
  rcases ord_trichotomy (isOrdinalM_mem ord hi) (isOrdinalM_mem ord hj) with lt|eq|gt
  · exact ⟨_,lift _ hi,_,lift _ hj,(embedG_mem_iff ℙ hG).mpr lt,
      fun x hx y hy => ⟨_,next,col x hx y hy,up⟩⟩
  · subst j
    have e := (embedG_inj ℙ hG).mp (left.symm.trans right)
    subst C
    exact ((cross a ha a ha).1 rfl).elim
  · exact ⟨_,lift _ hj,_,lift _ hi,(embedG_mem_iff ℙ hG).mpr gt,
      fun y hy x hx => ⟨_,next,(symm y x).trans (col x hx y hy),up⟩⟩

#print axioms strong_realize
end E949.Prep.Code

