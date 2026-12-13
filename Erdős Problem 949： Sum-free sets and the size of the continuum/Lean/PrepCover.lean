import CHRequests
import Erdos1127.Forcing.Cardinals
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.CHStage
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem thin_cover {μ κ R X A : M} (hμ : IsInfCardinalM μ) (hκ : IsInfCardinalM κ)
    (large : CardLeM (succCardM μ) κ) (sub : X ⊆ₘ R) (seed : CardLeM X κ)
    (Ane : ∃ p, p ∈ₘ A)
    {foot : M → M} (hf : DefFn1 M foot)
    (inside : ∀ p, p ∈ₘ A → foot p ⊆ₘ R)
    (size : ∀ p, p ∈ₘ A → CardLeM (foot p) κ)
    {codes : M → M} (hc : DefFn1 M codes)
    (bound : ∀ H, CardLeM H κ → CardLeM (codes H) κ)
    (lift : ∀ H L, H ⊆ₘ L → codes H ⊆ₘ codes L)
    {test : M → M → Prop} (ht : Def2 M test)
    (reflect : ∀ W, X ⊆ₘ W → W ⊆ₘ R → ∀ p, p ∈ₘ A →
      ∃ D, D ⊆ₘ W ∧ CardLeM D μ ∧ ∀ H, D ⊆ₘ H → H ⊆ₘ W →
        ∃ r, r ∈ₘ codes H ∧ test r p ∧ ∀ q, q ∈ₘ A → test r q → foot q ⊆ₘ W → p=q) :
    CardLeM A κ := by
  have valid : Def1 M (fun r => ∃ p, p ∈ₘ A ∧ test r p) :=
    Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const A)).and ht)
  obtain ⟨pick,hp,correct⟩ := CH.select_internal (codes R) A
    ((Def2.of_def1_left valid).imp ht) (by
      intro r _
      by_cases h : ∃ p, p ∈ₘ A ∧ test r p
      · obtain ⟨p,ha,hr⟩ := h
        exact ⟨p,ha,fun _ => hr⟩
      · obtain ⟨p,ha⟩ := Ane
        exact ⟨p,ha,fun h' => (h h').elim⟩)
  let step := fun H => sUnionM (imageM (codes H) (hp.comp hf))
  have ds : DefFn1 M step := (hc.comp (image_def (hp.comp hf))).comp defFn1_sUnionM
  have cap : ∀ H, H ⊆ₘ R → CardLeM H κ → step H ⊆ₘ R ∧ CardLeM (step H) κ := by
    intro H hr hk
    have each : ∀ Y, Y ∈ₘ imageM (codes H) (hp.comp hf) → Y ⊆ₘ R ∧ CardLeM Y κ := by
      intro Y hy
      obtain ⟨r,h,rfl⟩ := (mem_imageM _).mp hy
      have ha := (correct _ (lift H R hr r h)).1
      exact ⟨inside _ ha,size _ ha⟩
    constructor
    · intro x hx
      obtain ⟨Y,hy,hx⟩ := mem_sUnionM.mp hx
      exact (each Y hy).1 x hx
    · exact cardLeM_sUnion hκ (image_bound (hp.comp hf) (bound _ hk)) (fun Y hy => (each Y hy).2)
  obtain ⟨W,xw,wr,wk,closed⟩ := close hμ hκ large sub seed ds cap
  apply cardLeM_trans _ (image_bound hp (bound W wk))
  apply cardLeM_of_subM
  intro p ha
  obtain ⟨D,dw,dm,hd⟩ := reflect W xw wr p ha
  obtain ⟨H,dh,hw,sh⟩ := closed D dw dm
  obtain ⟨r,rh,rt,uniq⟩ := hd H dh hw
  have co := correct r (lift H R (subM_trans hw wr) r rh)
  have eq := uniq _ co.1 (co.2 ⟨p,ha,rt⟩) (fun x hx =>
    sh x (mem_sUnionM.mpr ⟨_,(mem_imageM _).mpr ⟨r,rh,rfl⟩,hx⟩))
  exact (mem_imageM hp).mpr ⟨r,lift H W hw r rh,eq.symm⟩
#print axioms thin_cover
end E949.Prep

