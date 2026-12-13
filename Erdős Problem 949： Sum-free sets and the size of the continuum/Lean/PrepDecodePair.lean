import PrepDecode
import PrepHit
import PrepColourInput
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model E949.PrepTower Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem decode_pair {K : M} {ht b g : M → M}
    (height : Double.HeightSpec K ht b b)
    (ord : IsOrdinalM K) (large : ∀ i, i ∈ₘ index M → index M ⊆ₘ b i)
    (dg : DefFn1 M g)
    (range : ∀ i, i ∈ₘ index M → ∀ x, x ∈ₘ K → ∀ y, y ∈ₘ K →
      g (opairM i (opairM x y)) ∈ₘ b i)
    (hit : ∀ i, i ∈ₘ index M → ∃ k, k ∈ₘ K ∧ IsRegularCardM k ∧
      Hit K k (b i) (fun x y => g (opairM i (opairM x y)))) :
    ∃ d r : M → M, DefFn1 M d ∧ DefFn1 M r ∧
      (∀ i, i ∈ₘ index M → ∀ x, x ∈ₘ K → ∀ y, y ∈ₘ K →
        d (opairM i (opairM x y)) ∈ₘ index M ∧
        CardLeM (r (opairM i (opairM x y))) (omegaM M)) ∧ LeafHit K ht d r := by
  obtain ⟨f,df,spec⟩ := decoder K height.defB height.hB large ord
  have onto := fun i hi => (spec i hi).2
  have de := (defFn1_fstM.comp df).comp2 dg defFn2_appM
  refine ⟨_,_,de.comp defFn1_sndM,de.comp defFn1_fstM,?_,?_⟩
  · intro i hi x hx y hy
    simp only [fstM_opairM]
    have mem := appM_mem (spec i hi).1 (range i hi x hx y hy)
    obtain ⟨a,ha,j,hj,eq⟩ := mem_prodM.mp mem
    rw [eq,sndM_opairM,fstM_opairM]
    obtain ⟨n,hn,e⟩ := (mem_finSubM.mp ha).2
    exact ⟨hj,cardLeM_trans (cardLeM_of_cardEqM e) (cardLeM_of_subM (omegaM_isOrdinal.1 _ hn))⟩
  intro r sr fr
  have sub : imageM r height.defHeight ⊆ₘ index M := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := (mem_imageM height.defHeight).mp hj
    exact height.heightMem _ (sr _ hx)
  obtain ⟨n,hn,hnr⟩ := fr
  have count := cardLeM_trans (cardLeM_of_cardEqM hnr) (cardLeM_of_subM (omegaM_isOrdinal.1 _ hn))
  obtain ⟨m,hm,h⟩ := CHStage.bounded ⟨omegaM_isCardinal,subM_refl _⟩ sub
    (CHStage.image_bound height.defHeight count)
  have rm : r ⊆ₘ b m := by
    intro x hx
    by_contra hn
    have lt := h _ ((mem_imageM height.defHeight).mpr ⟨x,hx,rfl⟩)
    exact mem_irreflM _ ((isOrdinalM_mem indexOrd hm).1 _ lt _
      (height.high _ hm _ (sr _ hx) hn))
  obtain ⟨k,hk,reg,hg⟩ := hit _ hm
  refine ⟨m,k,hm,reg,hk,?_⟩
  intro I J A B d ki kj da db sa sb ba bb ha hb _ hd
  obtain ⟨d',hd',lt⟩ := later hd
  obtain ⟨v,hv,eq⟩ := onto _ hm (opairM r d')
    (opairM_mem_prodM.mpr ⟨mem_finSubM.mpr ⟨rm,n,hn,hnr⟩,hd'⟩)
  obtain ⟨i,j,hi,hj,pair⟩ := hg I J A B (fun _ => v) ki kj da db
    (DefFn1.const v) sa sb (fun _ _ => hv) ba bb
  refine ⟨i,j,hi,hj,?_⟩
  intro x hx y hy
  have e := (pair _ hx _ hy).2
  simp only [fstM_opairM,e,eq,sndM_opairM]
  exact ⟨subM_refl _,lt⟩
#print axioms decode_pair
end E949.Prep
