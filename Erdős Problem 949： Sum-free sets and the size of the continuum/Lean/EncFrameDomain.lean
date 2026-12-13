import EncFrame
import EncDef
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open E949.Restriction.Padding
open scoped FirstOrder
namespace E949.Enc
noncomputable section
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {α : Type} [LinearOrder α] [OrderBot α]

open Erdos1127.Forcing

def frameFiber (O V E : M) :=
  singM E ×ₘ (funsM E O ×ₘ (funsM (E ×ₘ E) O ×ₘ
    (powersetM ((E ×ₘ E) ×ₘ E) ×ₘ powersetM V)))

theorem def_frameFiber (O V : M) : DefFn1 M (frameFiber O V) := by
  have sq := (id_def (M := M)).comp2 id_def defFn2_prodM
  have ht := id_def.comp2 (DefFn1.const O) defFn2_funsM
  have pr := sq.comp2 (DefFn1.const O) defFn2_funsM
  have cl := (sq.comp2 id_def defFn2_prodM).comp defFn1_powersetM
  have h := cl.comp2 (DefFn1.const (powersetM V)) defFn2_prodM
  exact defFn1_singM.comp2 (ht.comp2 (pr.comp2 h defFn2_prodM) defFn2_prodM) defFn2_prodM

def FrameDomain (K O V : M) := sUnionM (imageM (finSubM K) (def_frameFiber O V))

theorem mem_frameDomain {K O V a : M} :
    a ∈ₘ FrameDomain K O V ↔
    ∃ E h r f S : M, a = packFrame E h r f S ∧ E ∈ₘ finSubM K ∧
      IsFuncM h E O ∧ IsFuncM r (E ×ₘ E) O ∧ f ⊆ₘ ((E ×ₘ E) ×ₘ E) ∧ S ⊆ₘ V := by
  rw [FrameDomain,mem_sUnionM]
  constructor
  · rintro ⟨b,hb,ha⟩
    obtain ⟨E,hE,rfl⟩ := (mem_imageM _).mp hb
    obtain ⟨E',hE',c,hc,rfl⟩ := mem_prodM.mp ha
    obtain rfl := mem_singM.mp hE'
    obtain ⟨h,hh,d,hd,rfl⟩ := mem_prodM.mp hc
    obtain ⟨r,hr,e,he,rfl⟩ := mem_prodM.mp hd
    obtain ⟨f,hf,S,hS,rfl⟩ := mem_prodM.mp he
    exact ⟨_,_,_,_,_,rfl,hE,mem_funsM.mp hh,mem_funsM.mp hr,mem_powersetM.mp hf,mem_powersetM.mp hS⟩
  · rintro ⟨E,h,r,f,S,rfl,hE,hh,hr,hf,hS⟩
    exact ⟨_,(mem_imageM _).mpr ⟨E,hE,rfl⟩,opairM_mem_prodM.mpr ⟨mem_singM.mpr rfl,
      opairM_mem_prodM.mpr ⟨mem_funsM.mpr hh,opairM_mem_prodM.mpr ⟨mem_funsM.mpr hr,
        opairM_mem_prodM.mpr ⟨mem_powersetM.mpr hf,mem_powersetM.mpr hS⟩⟩⟩⟩⟩

theorem finite_function {I : Type} [Finite I] {E O : M} (lab vals : I → M)
    (inj : Function.Injective lab) (rep : ∀ x, x ∈ₘ E ↔ ∃ i, lab i = x)
    (bound : ∀ i, vals i ∈ₘ O) :
    ∃ h : M, IsFuncM h E O ∧ ∀ i, (h ⬝ₘ lab i) = vals i := by
  obtain ⟨h,_,hh⟩ := finite_realize (Set.finite_range (fun i => opairM (lab i) (vals i)))
  have graph : ∀ x, x ∈ₘ h ↔ ∃ i, opairM (lab i) (vals i) = x := Set.ext_iff.mp hh
  have fn : IsFuncM h E O := by
    constructor
    · intro x hx
      obtain ⟨i,rfl⟩ := (graph x).mp hx
      exact opairM_mem_prodM.mpr ⟨(rep _).mpr ⟨_,rfl⟩,bound i⟩
    · intro x hx
      obtain ⟨i,rfl⟩ := (rep x).mp hx
      refine ⟨_,bound i,(graph _).mpr ⟨_,rfl⟩,?_⟩
      intro y hy
      obtain ⟨j,eq⟩ := (graph _).mp hy
      obtain ⟨e,eq'⟩ := opairM_inj eq
      obtain rfl := inj e
      exact eq'.symm
  exact ⟨h,fn,fun i => appM_eq_of_mem fn ((graph _).mpr ⟨i,rfl⟩)⟩
end
end E949.Enc
