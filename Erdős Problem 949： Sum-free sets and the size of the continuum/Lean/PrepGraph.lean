import PrepCover
import PrepSmall
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.CHStage
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem graph_bound {μ κ A : M} (hm : IsInfCardinalM μ) (hk : IsInfCardinalM κ)
    (big : CardLeM (succCardM μ) κ) (mk : CardLeM μ κ)
    (exp : ∀ H, CardLeM H κ → CardLeM (funsM μ H) κ)
    (ne : ∃ p, p ∈ₘ A)
    {graph foot : M → M} (hg : DefFn1 M graph) (hf : DefFn1 M foot)
    (gs : ∀ p, p ∈ₘ A → CardLeM (graph p) μ)
    (fs : ∀ p, p ∈ₘ A → CardLeM (foot p) μ)
    (agree : ∀ p q, p ∈ₘ A → q ∈ₘ A →
      (∀ x y : M, opairM x y ∈ₘ graph p → x ∈ₘ foot q → y ∈ₘ μ ∧ opairM x y ∈ₘ graph q) → p = q)
    (vals : ∀ p, p ∈ₘ A → ∀ x y, opairM x y ∈ₘ graph p → y ∈ₘ μ) :
    CardLeM A κ := by
  let spread := fun p => foot p ×ₘ μ
  have ds : DefFn1 M spread := product_def hf (DefFn1.const μ)
  let R := sUnionM (imageM A ds)
  have ht : Def2 M (fun r q => r ⊆ₘ graph q) := by
    have h := Def2.ex_of_def3 ((Def3.of_def2_12 hg).and (Def3.of_def2_02 def2_subM))
    exact h.iff_of_equiv fun r q => by simp
  apply thin_cover (μ := μ) (R := R) (X := emptyM M) hm hk big
    (fun x h => (notMem_emptyM _ h).elim)
    (cardLeM_of_subM (fun x h => (notMem_emptyM _ h).elim)) ne ds
    (fun p hp x hx => mem_sUnionM.mpr ⟨_,(mem_imageM ds).mpr ⟨p,hp,rfl⟩,hx⟩)
    (fun p hp => cardLeM_trans (cardLeM_prod hm (fs p hp) (cardLeM_refl _)) mk)
    (smallSub_def μ) (fun H h => smallSub_bound hk (exp H h))
    (fun H L sub r hr => mem_smallSub.mpr ⟨subM_trans (mem_smallSub.mp hr).1 sub,
      (mem_smallSub.mp hr).2⟩) ht
  intro W _ _ p hp
  let D := graph p ∩ₘ W
  have dw : D ⊆ₘ W := fun _ h => (mem_interM.mp h).2
  have dg : D ⊆ₘ graph p := fun _ h => (mem_interM.mp h).1
  have dm := cardLeM_trans (cardLeM_of_subM dg) (gs p hp)
  refine ⟨D,dw,dm,fun H dh _ => ⟨D,mem_smallSub.mpr ⟨dh,dm⟩,dg,?_⟩⟩
  intro q hq dq qw
  apply agree p q hp hq
  intro x y xy xq
  have hy := vals p hp x y xy
  exact ⟨hy,dq _ (mem_interM.mpr ⟨xy,qw _ (opairM_mem_prodM.mpr ⟨xq,hy⟩)⟩)⟩
#print axioms graph_bound
end E949.Prep
