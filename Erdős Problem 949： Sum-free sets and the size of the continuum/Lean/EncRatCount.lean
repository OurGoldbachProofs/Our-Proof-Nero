import EncRatSpace
import EncSyntax
import EncClosureSize

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    {D : M} {add : M → M → M}

private theorem infNat : IsInfCardinalM (omegaM M) :=
  ⟨omegaM_isCardinal,subM_refl _⟩

theorem atlas_space (atlas : Atlas D add) (wf : WellFounded (L_ZFC.Mem (M := M))) :
    ∀ U : M, U ∈ₘ D → CardLeM U (omegaM M) := by
  intro U hu
  obtain ⟨n,A,rfl,_⟩ := atlas.localSpace U hu
  exact space_card A wf

variable {κ : M}

private theorem image_bound {X : M} {f : M → M} (hf : DefFn1 M f)
    (small : CardLeM X κ) : CardLeM (imageM X hf) κ := by
  have hy : ∀ a : M, a ∈ₘ X → f a ∈ₘ imageM X hf :=
    fun a h => (mem_imageM hf).mpr ⟨a,h,rfl⟩
  apply cardLeM_trans _ small
  apply cardLeM_of_surj (isFuncM_mkFuncM hf hy)
  intro y h
  obtain ⟨a,ha,rfl⟩ := (mem_imageM hf).mp h
  exact ⟨a,ha,appM_mkFuncM hf hy ha⟩

private theorem binary_cover (hκ : IsInfCardinalM κ) {f : M → M → M} (hf : DefFn2 M f) {X Y : M}
    (hx : CardLeM X κ) (hy : CardLeM Y κ) :
    ∃ Z : M, CardLeM Z κ ∧
      ∀ x, x ∈ₘ X → ∀ y, y ∈ₘ Y → f x y ∈ₘ Z := by
  have hd : DefFn1 M (fun p => f (fstM p) (sndM p)) := defFn1_fstM.comp2 defFn1_sndM hf
  refine ⟨imageM (X ×ₘ Y) hd,image_bound hd (cardLeM_prod hκ hx hy),?_⟩
  intro x h y k
  exact (mem_imageM hd).mpr ⟨opairM x y,opairM_mem_prodM.mpr ⟨h,k⟩,by rw [fstM_opairM,sndM_opairM]⟩

theorem atlas_maps_bound (hκ : IsInfCardinalM κ) (had : DefFn2 M add) (atlas : Atlas D add)
    (small : CardLeM D κ) (wf : WellFounded (L_ZFC.Mem (M := M))) :
    ∃ T : M, CardLeM T κ ∧
      ∀ U, U ∈ₘ D → ∀ V, V ∈ₘ D → ∀ f, MidMapM U V add add f → f ∈ₘ T := by
  let R := powersetM (sUnionM D ×ₘ sUnionM D)
  have hd : Def2 M (fun p f => MidMapM (fstM p) (sndM p) add add f) := by
    apply curry₂
    exact comp₃ (def_MidMapM had had) (defFn1_fstM.comp defFn1_fstM)
      (defFn1_fstM.comp defFn1_sndM) defFn1_sndM
  have hf := CHClosure.section_def hd R
  refine ⟨sUnionM (imageM (D ×ₘ D) hf),?_,?_⟩
  · apply cardLeM_sUnion hκ (image_bound hf (cardLeM_prod hκ small small))
    intro T ht
    obtain ⟨p,hp,rfl⟩ := (mem_imageM hf).mp ht
    obtain ⟨U,hu,V,hv,rfl⟩ := mem_prodM.mp hp
    obtain ⟨n,A,ea,da⟩ := atlas.localSpace U hu
    obtain ⟨m,B,eb,db⟩ := atlas.localSpace V hv
    apply cardLeM_trans _ (cardLeM_of_subM hκ.2)
    apply affine_countable A B wf
    intro f h
    have he := ((mem_sepM _).mp h).2
    rw [ea,eb,da,db]
    simpa only [fstM_opairM,sndM_opairM] using he
  · intro U hu V hv f h
    apply mem_sUnionM.mpr
    refine ⟨_,(mem_imageM hf).mpr ⟨opairM U V,opairM_mem_prodM.mpr ⟨hu,hv⟩,rfl⟩,?_⟩
    apply (mem_sepM _).mpr
    refine ⟨mem_powersetM.mpr ?_,by simpa only [fstM_opairM,sndM_opairM] using h⟩
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prodM.mp (h.1.1 z hz)
    exact opairM_mem_prodM.mpr ⟨mem_sUnionM.mpr ⟨U,hu,hx⟩,mem_sUnionM.mpr ⟨V,hv,hy⟩⟩

theorem syntax_step_bound (hκ : IsInfCardinalM κ) (had : DefFn2 M add) (atlas : Atlas D add)
    (small : CardLeM D κ) (wf : WellFounded (L_ZFC.Mem (M := M)))
    {L B : M} (hl : L ∈ₘ finSubM (syntaxUniverse D))
    (hb : B ⊆ₘ syntaxUniverse D)
    (out : ∀ p, p ∈ₘ B → syntaxStep add had L p) : CardLeM B κ := by
  obtain ⟨sub,fin⟩ := mem_finSubM.mp hl
  have sl : CardLeM L κ := by
    obtain ⟨k,hk,eq⟩ := fin
    exact cardLeM_trans (cardLeM_of_cardEqM eq)
      (cardLeM_of_subM (hκ.1.1.1 k (hκ.2 k hk)))
  have fst : ∀ a, a ∈ₘ L → fstM a ∈ₘ D := by
    intro a ha
    obtain ⟨u,hu,v,_,rfl⟩ := mem_prodM.mp (sub a ha)
    rwa [fstM_opairM]
  have snd : ∀ a, a ∈ₘ L → sndM a ∈ₘ imageM L defFn1_sndM :=
    fun a ha => (mem_imageM _).mpr ⟨a,ha,rfl⟩
  have parts := image_bound defFn1_sndM sl
  obtain ⟨T,st,tm⟩ := atlas_maps_bound hκ had atlas small wf
  obtain ⟨U,su,mu⟩ := binary_cover hκ defFn2_unionM parts parts
  obtain ⟨I,si,mi⟩ := binary_cover hκ defFn2_interM parts parts
  obtain ⟨H,sh,mh⟩ := binary_cover hκ (defFn2_dyHullM add had) small parts
  obtain ⟨R,sr,mr⟩ := binary_cover hκ def_affineImageM st parts
  obtain ⟨P,sp,mp⟩ := binary_cover hκ def_affinePreimageM (cardLeM_prod hκ small st) parts
  have sf := cardLeM_finSubM hκ (cardLeM_sUnion hκ small (fun U hU => cardLeM_trans (atlas_space atlas wf U hU) (cardLeM_of_subM hκ.2)))
  have cover := cardLeM_union hκ sf (cardLeM_union hκ small (cardLeM_union hκ su
    (cardLeM_union hκ si (cardLeM_union hκ sh (cardLeM_union hκ sr sp)))))
  apply cardLeM_trans (cardLeM_of_subM ?_) (cardLeM_prod hκ small cover)
  intro p hp
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_prodM.mp (hb p hp)
  apply opairM_mem_prodM.mpr
  refine ⟨hu,?_⟩
  simp only [mem_unionM]
  have h := out _ hp
  simp only [syntaxStep,fstM_opairM,sndM_opairM] at h
  rcases h.2 with hf|he|⟨a,b,ha,hb,_,_,he|he⟩|⟨a,ha,_,he⟩|⟨a,f,ha,hm,he⟩|⟨a,f,ha,hm,he⟩
  · exact Or.inl (mem_finSubM.mpr ⟨mem_powersetM.mp hv,hf⟩)
  · exact Or.inr (Or.inl (he.symm ▸ hu))
  · rw [he]; exact Or.inr (Or.inr (Or.inl (mu _ (snd a ha) _ (snd b hb))))
  · rw [he]; exact Or.inr (Or.inr (Or.inr (Or.inl (mi _ (snd a ha) _ (snd b hb)))))
  · rw [he]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mh _ hu _ (snd a ha))))))
  · rw [he]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (mr _ (tm _ (fst a ha) _ hu f hm) _ (snd a ha)))))))
  · rw [he]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (mp _ (opairM_mem_prodM.mpr ⟨hu,tm _ hu _ (fst a ha) f hm⟩) _ (snd a ha)))))))

theorem syntax_bound (hκ : IsInfCardinalM κ) (had : DefFn2 M add)
    (atlas : Atlas D add) (small : CardLeM D κ) (wf : WellFounded (L_ZFC.Mem (M := M))) :
    CardLeM (sepM (syntaxUniverse D) (least_def (syntaxUniverse D) (syntaxStep_def add had))) κ := by
  apply least_bound hκ (syntaxStep_def add had)
  intro L hl
  exact syntax_step_bound hκ had atlas small wf hl (sepM_sub _) (fun _ h => ((mem_sepM _).mp h).2)

theorem atlas_maps (had : DefFn2 M add) (atlas : Atlas D add)
    (small : CardLeM D (omegaM M)) (wf : WellFounded (L_ZFC.Mem (M := M))) :
    ∃ T : M, CardLeM T (omegaM M) ∧
      ∀ U, U ∈ₘ D → ∀ V, V ∈ₘ D → ∀ f, MidMapM U V add add f → f ∈ₘ T :=
  atlas_maps_bound infNat had atlas small wf


theorem syntax_step_small (had : DefFn2 M add) (atlas : Atlas D add)
    (small : CardLeM D (omegaM M)) (wf : WellFounded (L_ZFC.Mem (M := M)))
    {L B : M} (hl : L ∈ₘ finSubM (syntaxUniverse D))
    (hb : B ⊆ₘ syntaxUniverse D)
    (out : ∀ p, p ∈ₘ B → syntaxStep add had L p) : CardLeM B (omegaM M) :=
  syntax_step_bound infNat had atlas small wf hl hb out


theorem syntax_countable (had : DefFn2 M add) (atlas : Atlas D add)
    (small : CardLeM D (omegaM M)) (wf : WellFounded (L_ZFC.Mem (M := M))) :
    CardLeM (sepM (syntaxUniverse D) (least_def (syntaxUniverse D) (syntaxStep_def add had))) (omegaM M) := by
  apply least_countable (syntaxStep_def add had)
  intro L hl
  exact syntax_step_small had atlas small wf hl (sepM_sub _) (fun _ h => ((mem_sepM _).mp h).2)

#print axioms syntax_bound
#print axioms syntax_countable
end E949.Enc
