import CHStage
import CHClosureFamily
import Erdos1127.Forcing.Cardinals

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Nice
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- Pack a definable family as one internal set of pairs. The code has
size at most μ whenever the index set and all the fibres do. -/
theorem pack {μ I U : M} (inf : IsInfCardinalM μ) (idx : CardLeM I μ)
    {A : M → M} (hA : DefFn1 M A)
    (bound : ∀ n, n ∈ₘ I → A n ⊆ₘ U ∧ CardLeM (A n) μ) :
    ∃ K : M, K ⊆ₘ (I ×ₘ U) ∧ CardLeM K μ ∧
      ∀ n : M, n ∈ₘ I → ∀ p : M, opairM n p ∈ₘ K ↔ p ∈ₘ A n := by
  have hp : Def3 M (fun t n p => opairM n p = t) :=
    Definable.reindex (g := (![1,2,0] : Fin 3 → Fin 3)) defFn2_opairM
  have code : Def1 M (fun t => ∃ n p, opairM n p = t ∧ p ∈ₘ A n) :=
    Def1.ex_of_def2 (Def2.ex_of_def3 (hp.and (Def3.of_def2_12 (CH.family_mem_def hA))))
  let K := sepM (I ×ₘ U) code
  have iffK : ∀ n : M, n ∈ₘ I → ∀ p : M, opairM n p ∈ₘ K ↔ p ∈ₘ A n := by
    intro n hn p
    rw [show K = sepM (I ×ₘ U) code from rfl,mem_sepM]
    constructor
    · rintro ⟨_,i,q,e,hq⟩
      obtain ⟨rfl,rfl⟩ := opairM_inj e
      exact hq
    · intro h
      exact ⟨opairM_mem_prodM.mpr ⟨hn,(bound n hn).1 p h⟩,n,p,rfl,h⟩
  have small : CardLeM (sUnionM (imageM I hA)) μ := by
    refine cardLeM_sUnion inf (CHStage.image_bound hA idx) ?_
    intro X hx
    obtain ⟨n,hn,rfl⟩ := (mem_imageM hA).mp hx
    exact (bound n hn).2
  refine ⟨K,sepM_sub code,cardLeM_trans (cardLeM_of_subM ?_) (cardLeM_prod inf idx small),iffK⟩
  intro t ht
  obtain ⟨n,hn,p,_,rfl⟩ := mem_prodM.mp ((mem_sepM code).mp ht).1
  exact opairM_mem_prodM.mpr ⟨hn,mem_sUnionM.mpr
    ⟨A n,(mem_imageM hA).mpr ⟨n,hn,rfl⟩,(iffK n hn p).mp ht⟩⟩

theorem assemble (ℙ : ForcingPoset M) {A : M → M} (hA : DefFn1 M A)
    (bound : ∀ n, n ∈ₘ omegaM M → A n ⊆ₘ ℙ.P ∧ CardLeM (A n) (omegaM M)) :
    ∃ K : M, K ⊆ₘ (omegaM M ×ₘ ℙ.P) ∧ CardLeM K (omegaM M) ∧
      ∀ n : M, n ∈ₘ omegaM M → ∀ p : M, opairM n p ∈ₘ K ↔ p ∈ₘ A n :=
  pack ⟨omegaM_isCardinal,subM_refl _⟩ (cardLeM_refl _) hA bound

#print axioms assemble
end E949.Nice
