import EncHullAbs
import EncDef
import EncFrameDef
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open E949.Restriction.Padding E949.Ranked
open scoped FirstOrder
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

noncomputable def activeM (U : M) := sUnionM (imageM U defFn1_domM)

theorem mem_activeM {U i : M} : i ∈ₘ activeM U ↔ ∃ v : M, v ∈ₘ U ∧ i ∈ₘ domM v := by
  rw [activeM,mem_sUnionM]
  constructor
  · rintro ⟨D,hD,hi⟩
    obtain ⟨v,hv,rfl⟩ := (mem_imageM defFn1_domM).mp hD
    exact ⟨v,hv,hi⟩
  · rintro ⟨v,hv,hi⟩
    exact ⟨_,(mem_imageM defFn1_domM).mpr ⟨v,hv,rfl⟩,hi⟩

theorem def_activeM : DefFn1 M activeM := by
  have d : Def2 M (fun U i => i ∈ₘ activeM U) := by
    have e : Def2 M (fun i v => i ∈ₘ domM v) :=
      curry₂ (comp₂ Def2.mem defFn1_fstM (defFn1_sndM.comp defFn1_domM))
    exact (Def2.ex_of_def3 ((Def3.of_def2_02 Def2.mem.swap).and
      (Def3.of_def2_12 e))).iff_of_equiv fun _ _ => mem_activeM.symm
  exact (Def2.all_of_def3 ((Def3.of_def2_02 d).iff
    (Def3.of_def2_12 Def2.mem.swap))).iff_of_equiv fun _ _ =>
      ⟨fun h => extM h,by rintro rfl z; rfl⟩

def touchesM (add : M → M → M) (S C : M) : Prop :=
  ∃ y : M, y ∈ₘ C ∧ ∃ d : M, d ∈ₘ S ∧ add d y ∈ₘ C

theorem def_touchesM (add : M → M → M) (had : DefFn2 M add) :
    Def2 M (touchesM add) := by
  unfold touchesM
  apply curry₂
  apply ex_def
  refine (comp₂ Def2.mem defFn1_sndM (defFn1_fstM.comp defFn1_sndM)).and ?_
  apply ex_def
  exact (comp₂ Def2.mem defFn1_sndM (defFn1_fstM.comp
    (defFn1_fstM.comp defFn1_fstM))).and
      (comp₂ Def2.mem (defFn1_sndM.comp2 (defFn1_fstM.comp defFn1_sndM) had)
        (defFn1_fstM.comp (defFn1_fstM.comp defFn1_sndM)))

theorem touches_iff {ι : Type} (A : Iso.Presentation M (ι → ℚ))
    {S C : M} (sub : S ⊆ₘ A.U) (subC : C ⊆ₘ A.U) :
    touchesM A.add S C ↔ ∃ x y : ι → ℚ,
      A.e x ∈ₘ C ∧ A.e y ∈ₘ C ∧ A.e (x-y) ∈ₘ S := by
  constructor
  · rintro ⟨v,hv,d,hd,he⟩
    obtain ⟨y,rfl⟩ := (A.rep _).mp (subC v hv)
    obtain ⟨z,rfl⟩ := (A.rep _).mp (sub d hd)
    rw [A.law] at he
    exact ⟨z+y,y,he,hv,by rwa [add_sub_cancel_right]⟩
  · rintro ⟨x,y,hx,hy,hxy⟩
    exact ⟨_,hy,_,hxy,by rwa [A.law,sub_add_cancel]⟩

theorem insert_presentation {ι : Type} (A : Iso.Presentation M (ι → ℚ))
    (p : ι → ℚ) {U : M} {D : Set (ι → ℚ)} (hu : members U = A.e '' D) :
    {u | A.e u ∈ₘ insertM (A.e p) U} = insert p D := by
  ext x
  change (A.e x ∈ₘ insertM (A.e p) U) ↔ _
  rw [mem_insertM,A.inj.eq_iff]
  have mem : A.e x ∈ₘ U ↔ x ∈ D := by
    change A.e x ∈ members U ↔ _
    rw [hu]
    constructor
    · rintro ⟨y,hy,h⟩
      exact A.inj h ▸ hy
    · exact fun h => ⟨_,h,rfl⟩
  rw [mem, Set.mem_insert_iff]

#print axioms def_activeM
#print axioms def_touchesM
end E949.Enc
