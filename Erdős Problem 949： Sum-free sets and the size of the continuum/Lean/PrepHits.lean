import PrepPick
import PrepWitness
import PrepFinite
import PrepHit
import PrepLayerHit
import PrepAvoid
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.Layer
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] [Countable M]
  (P : ForcingPoset M) (K : M) {θ L : M} (hθ : regularOn θ L)
  {G : Set M} (hG : IsGenericFilter (prodPoset P (slicePoset (K ×ₘ K) hθ)) G)
local notation "ℙ" => prodPoset P (slicePoset (K ×ₘ K) hθ)
local notation "ι" => embedG ℙ hG
local notation "N" => ForcingExt ℙ hG

theorem hits (seq : IsFuncM θ (domM θ) (ranM θ)) (dom : L ⊆ₘ domM θ)
    {f : N} (hf : ∀ p q, opairM p q ∈ G → ∀ i, i ∈ₘ L → ∀ x b, opairM x b ∈ₘ (q ⬝ₘ i) →
        (f ⬝ₘ ι (opairM i x)) = ι b)
    {i : M} (hi : i ∈ₘ L) {k : N} (hk : IsInfCardinalM k)
    (small : ∀ p ∈ G, CardLtM (ι (endpoints i p)) k) :
    Hit (ι K) k (ι (θ ⬝ₘ i)) (fun x y => f ⬝ₘ opairM (ι i) (opairM x y)) := by
  intro I J A B d ki kj da db dd sa sb sd a b
  have dp := DefFn1.comp2 da dd defFn2_opairM
  obtain ⟨τ,hτ⟩ := Quotient.exists_rep (show N from imageM I dp)
  obtain ⟨σ,hσ⟩ := Quotient.exists_rep (show N from imageM J db)
  change mkExt ℙ hG τ = imageM I dp at hτ
  change mkExt ℙ hG σ = imageM J db at hσ
  have old : ∀ j, j ∈ₘ I → ∃ u v, u ∈ₘ finSubM K ∧ v ∈ₘ (θ ⬝ₘ i) ∧ A j = ι u ∧ d j = ι v := by
    intro j hj
    have hm : A j ∈ₘ ι (finSubM K) := by
      rw [fin_abs]
      exact mem_finSubM.mpr ⟨sa j hj,a.1 j hj⟩
    obtain ⟨u,hu,eu⟩ := (mem_embedG_iff ℙ hG _ _).mp hm
    obtain ⟨v,hv,ev⟩ := (mem_embedG_iff ℙ hG _ _).mp (sd j hj)
    exact ⟨u,v,hu,hv,eu,ev⟩
  by_contra fail
  obtain ⟨p,hp,avoidW⟩ := avoid_below ℙ hG (witness_def ℙ i τ σ) (by
    rintro p hp ⟨u,v,hu,hv,edges⟩
    have eu : ι u ∈ₘ mkExt ℙ hG τ := ⟨p,hp,hu⟩
    have ev : ι v ∈ₘ mkExt ℙ hG σ := ⟨p,hp,hv⟩
    rw [hτ] at eu
    rw [hσ] at ev
    obtain ⟨j,hj,ej⟩ := (mem_imageM dp).mp eu
    obtain ⟨l,hl,el⟩ := (mem_imageM db).mp ev
    obtain ⟨s,t,_,_,es,et⟩ := old j hj
    rw [es,et,← embedG_opairM] at ej
    have eq := (embedG_inj ℙ hG).mp ej
    subst u
    rw [fstM_opairM,sndM_opairM] at edges
    apply fail
    refine ⟨j,l,hj,hl,?_⟩
    rw [es,et,el]
    intro x hx y hy
    obtain ⟨x',hx',rfl⟩ := (mem_embedG_iff ℙ hG _ _).mp hx
    obtain ⟨y',hy',rfl⟩ := (mem_embedG_iff ℙ hG _ _).mp hy
    obtain ⟨r,_,q,_,rfl⟩ := mem_prodM.mp (hG.sub_P _ hp)
    rw [sndM_opairM] at edges
    dsimp only
    rw [← embedG_opairM,← embedG_opairM]
    exact ⟨fun e => (edges x' hx' y' hy').1 ((embedG_inj ℙ hG).mp e),
      hf r q hp i hi _ _ (edges x' hx' y' hy').2⟩)
  obtain ⟨u,du,hu⟩ := pick ℙ hG dp ((finSubM K) ×ₘ (θ ⬝ₘ i)) (by
    intro j hj
    obtain ⟨s,t,hs,ht,es,et⟩ := old j hj
    rw [es,et,← embedG_opairM]
    exact (embedG_mem_iff ℙ hG).mpr (opairM_mem_prodM.mpr ⟨hs,ht⟩)) τ hτ hp
  obtain ⟨v,dv,hv⟩ := pick ℙ hG db (finSubM K) (by
    intro j hj
    rw [fin_abs]
    exact mem_finSubM.mpr ⟨sb j hj,b.1 j hj⟩) σ hσ hp
  have defE := endpoints_def i
  let E := mkFuncM (ℙ).P defE
  have bound : ∀ p, p ∈ₘ (ℙ).P → endpoints i p ∈ₘ imageM (ℙ).P defE :=
    fun p hp => (mem_imageM defE).mpr ⟨p,hp,rfl⟩
  have evalE : ∀ q ∈ G, (ι E ⬝ₘ ι q) = ι (endpoints i q) := by
    intro q hq
    unfold E
    rw [embedG_appM ℙ hG (isFuncM_mkFuncM defE bound) (hG.sub_P _ hq),
      appM_mkFuncM defE bound (hG.sub_P _ hq)]
  obtain ⟨j,l,hj,hl,aj,bl⟩ := avoid (v := fun l => ι E ⬝ₘ v l) hk ki kj da db
    (du.comp (DefFn2.fix_left defFn2_appM (ι E))) a b (by
      intro j hj
      obtain ⟨q,hq,_,_,_,_,eq⟩ := hu j hj
      rw [eq,evalE q hq]
      exact (small q hq).1) (by
      intro l hl
      obtain ⟨q,hq,_,_,_,_,eq⟩ := hv l hl
      rw [eq,evalE q hq]
      exact small q hq)
  obtain ⟨q,hq,w,qp,cq,ew,eq⟩ := hu j hj
  obtain ⟨r,hr,z,rp,cr,ez,er⟩ := hv l hl
  obtain ⟨s,t,hs,ht,es,et⟩ := old j hj
  rw [es,et,← embedG_opairM] at ew
  have ew' := (embedG_inj ℙ hG).mp ew
  subst w
  rw [es,er,evalE r hr] at aj
  rw [ez,eq,evalE q hq,es] at bl
  have hz : z ∈ₘ finSubM K := by
    apply (embedG_mem_iff ℙ hG).mp
    rw [fin_abs,← ez]
    exact mem_finSubM.mpr ⟨sb l hl,b.1 l hl⟩
  obtain ⟨c,hc,cq',cr'⟩ := hG.compat hq hr
  have disj : ∀ x, x ∈ₘ s → ¬ x ∈ₘ z := fun x hx h =>
    (bl _ ((embedG_mem_iff ℙ hG).mpr h)).2 ((embedG_mem_iff ℙ hG).mpr hx)
  obtain ⟨m,_,mq,mr,vals⟩ := Layer.hit P K hθ seq hi (dom i hi)
    (hG.sub_P _ hq) (hG.sub_P _ hr) ⟨c,hG.sub_P _ hc,cq',cr'⟩
    (mem_finSubM.mp hs).1 (mem_finSubM.mp hz).1 (mem_finSubM.mp hs).2 (mem_finSubM.mp hz).2
    disj (fun _ h h' => (bl _ ((embedG_mem_iff ℙ hG).mpr h)).1 ((embedG_mem_iff ℙ hG).mpr h'))
    (fun _ h h' => aj _ ((embedG_mem_iff ℙ hG).mpr h) ((embedG_mem_iff ℙ hG).mpr h')) ht
  apply avoidW m (ple_trans ℙ mq qp)
  refine ⟨opairM s t,z,forcesMem_le ℙ mq cq,forcesMem_le ℙ mr cr,?_⟩
  rw [fstM_opairM,sndM_opairM]
  exact fun x hx y hy => ⟨fun e => disj x hx (e.symm ▸ hy),vals x hx y hy⟩
#print axioms hits
end E949.Prep



