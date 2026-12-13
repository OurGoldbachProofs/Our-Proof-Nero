import PrepColourInput
import CHRequests
import CHSuccessor
import EncDef

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model E949.CHStage E949.Enc
open scoped FirstOrder
namespace E949.Prep.Colour
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
local notation "ω₁" => succCardM (omegaM M)

theorem inf : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal,subM_refl _⟩

theorem union_ord {S : M} (sub : S ⊆ₘ ω₁) (small : CardLeM S (omegaM M)) :
    sUnionM S ∈ₘ ω₁ := by
  have ho := (succCardM_spec (M := M) omegaM_isCardinal).1.1
  have hord : IsOrdinalM (sUnionM S) :=
    isOrdinalM_sUnion (fun z hz => isOrdinalM_mem ho (sub z hz))
  obtain ⟨α,hα,hsub⟩ := bounded inf sub small
  have ha := isOrdinalM_mem ho hα
  have hle : sUnionM S ⊆ₘ α := by
    intro z hz
    obtain ⟨t,ht,hzt⟩ := mem_sUnionM.mp hz
    exact ha.1 t (hsub t ht) z hzt
  rcases (ord_sub_iff hord ha).mp hle with h|h
  · exact ho.1 α hα _ h
  · exact h.symm ▸ hα

variable (height : M → M) {f : M → M} (hf : DefFn1 M f)

noncomputable def table (x y : M) : M :=
  imageM (height x ×ₘ pairM (opairM x y) (opairM x y)) hf

theorem mem_table {x y z : M} :
    z ∈ₘ table height hf x y ↔ ∃ i, i ∈ₘ height x ∧ f (opairM i (opairM x y)) = z := by
  unfold table
  rw [mem_imageM]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨i,hi,t,ht,rfl⟩ := mem_prodM.mp hp
    have e := (mem_pairM.mp ht).elim id id
    exact ⟨i,hi,by rw [e]⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,opairM_mem_prodM.mpr ⟨hi,mem_pairM.mpr (Or.inl rfl)⟩,rfl⟩

theorem table_small {x : M} (hx : height x ∈ₘ ω₁) (y : M) :
    CardLeM (table height hf x y) (omegaM M) :=
  image_bound hf (cardLeM_prod inf (smaller_than_succ omegaM_isCardinal hx)
    (CH.countable_singleton _))

theorem def_table (hh : DefFn1 M height) {a b : M → M} (da : DefFn1 M a) (db : DefFn1 M b) :
    DefFn1 M (fun t => table height hf (a t) (b t)) := by
  have p := da.comp2 db defFn2_opairM
  exact (product_def (da.comp hh) (p.comp2 p defFn2_pairM)).comp (image_def hf)

variable (g w : M → M → M)

noncomputable def palette (x y : M) : M :=
  (pairM (height x) (height x) ∪ₘ pairM (g x y) (w x y)) ∪ₘ table height hf x y

noncomputable def rank (x y : M) : M :=
  sUnionM (palette height hf g w x y ∪ₘ palette height hf g w y x)

theorem def_palette (hh : DefFn1 M height) (dg : DefFn2 M g) (dw : DefFn2 M w)
    {a b : M → M} (da : DefFn1 M a) (db : DefFn1 M b) :
    DefFn1 M (fun t => palette height hf g w (a t) (b t)) := by
  have h := da.comp hh
  exact ((h.comp2 h defFn2_pairM).comp2
    ((da.comp2 db dg).comp2 (da.comp2 db dw) defFn2_pairM) defFn2_unionM).comp2
    (def_table height hf hh da db) defFn2_unionM

theorem def_rank (hh : DefFn1 M height) (dg : DefFn2 M g) (dw : DefFn2 M w) :
    DefFn2 M (rank height hf g w) := by
  apply fn₂
  have p := def_palette height hf g w hh dg dw defFn1_fstM defFn1_sndM
  have q := def_palette height hf g w hh dg dw defFn1_sndM defFn1_fstM
  exact (p.comp2 q defFn2_unionM).comp defFn1_sUnionM

theorem symm_rank (x y : M) : rank height hf g w x y = rank height hf g w y x := by
  unfold rank
  congr 1
  exact extM fun _ => by rw [mem_unionM,mem_unionM,or_comm]

theorem rank_sub {x y c : M} (h : c ∈ₘ palette height hf g w x y) :
    c ⊆ₘ rank height hf g w x y :=
  fun _ hz => mem_sUnionM.mpr ⟨c,mem_unionM.mpr (Or.inl h),hz⟩

theorem ge_height (x y : M) : height x ⊆ₘ rank height hf g w x y :=
  rank_sub height hf g w (mem_unionM.mpr (Or.inl
    (mem_unionM.mpr (Or.inl (mem_pairM.mpr (Or.inl rfl))))))

theorem ge_matrix (x y : M) : g x y ⊆ₘ rank height hf g w x y :=
  rank_sub height hf g w (mem_unionM.mpr (Or.inl
    (mem_unionM.mpr (Or.inr (mem_pairM.mpr (Or.inl rfl))))))

theorem ge_zero (x y : M) : w x y ⊆ₘ rank height hf g w x y :=
  rank_sub height hf g w (mem_unionM.mpr (Or.inl
    (mem_unionM.mpr (Or.inr (mem_pairM.mpr (Or.inr rfl))))))

theorem ge_layer {i x : M} (hi : i ∈ₘ height x) (y : M) :
    f (opairM i (opairM x y)) ⊆ₘ rank height hf g w x y :=
  rank_sub height hf g w (mem_unionM.mpr (Or.inr
    ((mem_table height hf).mpr ⟨i,hi,rfl⟩)))

end E949.Prep.Colour
