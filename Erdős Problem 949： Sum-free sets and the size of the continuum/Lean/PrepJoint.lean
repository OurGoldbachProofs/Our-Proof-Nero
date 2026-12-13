import PrepGraph
import PrepProduct
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.CHStage
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
theorem joint (P : ForcingPoset M) {μ κ A : M} (hm : IsInfCardinalM μ)
    (hk : IsInfCardinalM κ) (big : CardLeM (succCardM μ) κ) (mk : CardLeM μ κ)
    (exp : ∀ H, CardLeM H κ → CardLeM (funsM μ H) κ)
    {graph foot val : M → M} (hg : DefFn1 M graph) (hf : DefFn1 M foot)
    (gs : ∀ p, p ∈ₘ A → CardLeM (graph p) μ)
    (fs : ∀ p, p ∈ₘ A → CardLeM (foot p) μ)
    (agree : ∀ p q, p ∈ₘ A → q ∈ₘ A → Forcing.compat P (val p) (val q) →
      (∀ x y : M, opairM x y ∈ₘ graph p → x ∈ₘ foot q → opairM x y ∈ₘ graph q) → p = q)
    (vals : ∀ p, p ∈ₘ A → ∀ x y, opairM x y ∈ₘ graph p → y ∈ₘ μ)
    (choose : ∀ C : M, ∀ test : M → M → Prop, Def2 M test →
      ∃ pick : M → M, DefFn1 M pick ∧ ∀ r, r ∈ₘ C → CardLeM (pick r) κ ∧
      (∀ x, x ∈ₘ pick r → x ∈ₘ A ∧ test r x) ∧
      ∀ x, x ∈ₘ A → test r x → ∃ y, y ∈ₘ pick r ∧ Forcing.compat P (val x) (val y)) :
    CardLeM A κ := by
  let spread := fun p => foot p ×ₘ μ
  have ds : DefFn1 M spread := product_def hf (DefFn1.const μ)
  let R := sUnionM (imageM A ds)
  have ht : Def2 M (fun r q => r ⊆ₘ graph q) := by
    have h := Def2.ex_of_def3 ((Def3.of_def2_12 hg).and (Def3.of_def2_02 def2_subM))
    exact h.iff_of_equiv fun r q => by simp
  obtain ⟨pick,hp,correct⟩ := choose (smallSub μ R) _ ht
  let chosen := fun H => sUnionM (imageM (smallSub μ H) hp)
  have dg : DefFn1 M chosen := ((smallSub_def μ).comp (image_def hp)).comp defFn1_sUnionM
  have bound : ∀ H, H ⊆ₘ R → CardLeM H κ → chosen H ⊆ₘ A ∧ CardLeM (chosen H) κ := by
    intro H hs hk'
    have each : ∀ Y, Y ∈ₘ imageM (smallSub μ H) hp → Y ⊆ₘ A ∧ CardLeM Y κ := by
      intro Y hy
      obtain ⟨r,hr,rfl⟩ := (mem_imageM hp).mp hy
      obtain ⟨hr1,hr2⟩ := mem_smallSub.mp hr
      have h := correct r (mem_smallSub.mpr ⟨subM_trans hr1 hs,hr2⟩)
      exact ⟨fun y hy => (h.2.1 y hy).1,h.1⟩
    constructor
    · intro x hx
      obtain ⟨Y,hy,hx⟩ := mem_sUnionM.mp hx
      exact (each Y hy).1 _ hx
    · exact cardLeM_sUnion hk (image_bound hp (smallSub_bound hk (exp H hk'))) (fun Y hy => (each Y hy).2)
  let step := fun H => sUnionM (imageM (chosen H) ds)
  have dstep : DefFn1 M step := (dg.comp (image_def ds)).comp defFn1_sUnionM
  have cap : ∀ H, H ⊆ₘ R → CardLeM H κ → step H ⊆ₘ R ∧ CardLeM (step H) κ := by
    intro H hs hc
    obtain ⟨sub,sz⟩ := bound H hs hc
    constructor
    · intro x hx
      obtain ⟨Y,hy,hx⟩ := mem_sUnionM.mp hx
      obtain ⟨p,ha,rfl⟩ := (mem_imageM ds).mp hy
      exact mem_sUnionM.mpr ⟨_,(mem_imageM ds).mpr ⟨p,sub _ ha,rfl⟩,hx⟩
    · apply cardLeM_sUnion hk (image_bound ds sz)
      intro Y hy
      obtain ⟨p,ha,rfl⟩ := (mem_imageM ds).mp hy
      exact cardLeM_trans (cardLeM_prod hm (fs p (sub _ ha)) (cardLeM_refl _)) mk
  obtain ⟨W,_,wr,wk,closed⟩ := close (X := emptyM M) hm hk big
    (fun _ h => (notMem_emptyM _ h).elim)
    (cardLeM_of_subM (fun _ h => (notMem_emptyM _ h).elim)) dstep cap
  apply cardLeM_trans _ (bound W wr wk).2
  apply cardLeM_of_subM
  intro p ha
  let D := graph p ∩ₘ W
  have dw : D ⊆ₘ W := fun _ h => (mem_interM.mp h).2
  have dp : D ⊆ₘ graph p := fun _ h => (mem_interM.mp h).1
  have dm := cardLeM_trans (cardLeM_of_subM dp) (gs p ha)
  obtain ⟨H,dh,_,sh⟩ := closed D dw dm
  have hd := correct D (mem_smallSub.mpr ⟨subM_trans dw wr,dm⟩)
  obtain ⟨q,hq,comp⟩ := hd.2.2 p ha dp
  have mem : q ∈ₘ chosen H := mem_sUnionM.mpr ⟨_,(mem_imageM hp).mpr
    ⟨D,mem_smallSub.mpr ⟨dh,dm⟩,rfl⟩,hq⟩
  have qw : spread q ⊆ₘ W := fun _ hx => sh _ (mem_sUnionM.mpr ⟨_,(mem_imageM ds).mpr ⟨q,mem,rfl⟩,hx⟩)
  obtain ⟨qa,dq⟩ := hd.2.1 q hq
  have eq := agree p q ha qa comp (fun x y xy xq =>
    dq _ (mem_interM.mpr ⟨xy,qw _ (opairM_mem_prodM.mpr ⟨xq,vals p ha x y xy⟩)⟩))
  rw [eq]
  exact mem_sUnionM.mpr ⟨_,(mem_imageM hp).mpr ⟨D,mem_smallSub.mpr ⟨dw,dm⟩,rfl⟩,hq⟩
#print axioms joint
end E949.Prep
