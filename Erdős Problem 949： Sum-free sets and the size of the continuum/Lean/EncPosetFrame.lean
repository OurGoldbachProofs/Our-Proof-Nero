import EncFrameDomain
import EncFrameDef
import EncPosetPiece
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Enc
open E949.External E949.Restriction
noncomputable section
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

structure FrameInputs (M : Type*) [L_ZFC.Structure M] [M ⊨ ZFC] where
  ht : M → M
  pair : M → M → M
  cl : M → M → M → Prop
  dht : DefFn1 M ht
  dpair : DefFn2 M pair
  dcl : Def3 M cl

namespace FrameInputs

theorem function_on {f : M → M} (hf : DefFn1 M f) :
    DefFn1 M (fun E => mkFuncM E hf) := by
  apply Def2.iff_of_equiv (R := fun E B => ∀ p : M,
    p ∈ₘ B ↔ ∃ i : M, i ∈ₘ E ∧ opairM i (f i) = p)
  · intro E B
    constructor
    · exact fun h => extM (fun p => (mem_mkFuncM hf).trans (h p).symm)
    · rintro rfl p
      exact mem_mkFuncM hf
  · have d := id_def.comp2 hf defFn2_opairM
    have e : Definable M (fun a : Fin 4 → M =>
        a 3 ∈ₘ a 0 ∧ opairM (a 3) (f (a 3)) = a 2) :=
      (Definable.mem 3 0).and
        (Definable.reindex (g := (![3,2] : Fin 2 → Fin 4)) d)
    apply Def2.all_of_def3
    apply (Def3.of_def2_12 Def2.mem.swap).iff
    exact (Definable.ex e).iff_of_equiv fun a => by
      apply exists_congr
      intro i
      simp only [Fin.snoc]; rfl

theorem filter_on {f : M → Prop} (hf : Def1 M f) :
    DefFn1 M (fun E => sepM E hf) := by
  apply Def2.iff_of_equiv (R := fun E B => ∀ p : M, p ∈ₘ B ↔ p ∈ₘ E ∧ f p)
  · intro E B
    constructor
    · exact fun h => extM (fun p => (mem_sepM hf).trans (h p).symm)
    · rintro rfl p; exact mem_sepM hf
  · exact Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).iff
      ((Def3.of_def2_02 Def2.mem.swap).and (Def3.of_def1_2 hf)))

variable (g : FrameInputs M)
theorem pair_code : DefFn1 M (fun x => g.pair (fstM x) (sndM x)) :=
  defFn1_fstM.comp2 defFn1_sndM g.dpair

theorem close_code : Def1 M (fun x => g.cl (fstM (fstM x)) (sndM (fstM x)) (sndM x)) :=
  comp₃ g.dcl (defFn1_fstM.comp defFn1_fstM) (defFn1_fstM.comp defFn1_sndM) defFn1_sndM

def asFrame (E S : M) : M :=
  packFrame E (mkFuncM E g.dht) (mkFuncM (E ×ₘ E) g.pair_code)
    (sepM ((E ×ₘ E) ×ₘ E) g.close_code) S

theorem def_asFrame : DefFn2 M g.asFrame := by
  have sq := (defFn1_fstM (M := M)).comp2 defFn1_fstM defFn2_prodM
  have h := defFn1_fstM.comp (function_on g.dht)
  have r := sq.comp (function_on g.pair_code)
  have c := (sq.comp2 defFn1_fstM defFn2_prodM).comp (filter_on g.close_code)
  have defn := defFn1_fstM.comp2
    (h.comp2 (r.comp2 (c.comp2 defFn1_sndM defFn2_opairM) defFn2_opairM) defFn2_opairM)
    defFn2_opairM
  exact fn₂ (f := g.asFrame) defn

theorem mem_domain {K O V E S : M} (fin : E ∈ₘ finSubM K) (sub : S ⊆ₘ V)
    (bh : ∀ i, i ∈ₘ E → g.ht i ∈ₘ O)
    (bp : ∀ i, i ∈ₘ E → ∀ j, j ∈ₘ E → g.pair i j ∈ₘ O) :
    g.asFrame E S ∈ₘ FrameDomain K O V := by
  refine mem_frameDomain.mpr ⟨E,_,_,_,S,rfl,fin,isFuncM_mkFuncM g.dht bh,
    isFuncM_mkFuncM g.pair_code ?_,sepM_sub _,sub⟩
  intro p hp
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_prodM.mp hp
  rw [fstM_opairM,sndM_opairM]
  exact bp i hi j hj

private theorem value {E i : M} {f : M → M} (hf : DefFn1 M f) (hi : i ∈ₘ E) :
    (mkFuncM E hf ⬝ₘ i) = f i :=
  appM_mkFuncM (Y := imageM E hf) hf (fun j hj => (mem_imageM hf).mpr ⟨j,hj,rfl⟩) hi

theorem height_on {E i : M} (S : M) (hi : i ∈ₘ E) :
    fHt (g.asFrame E S) i = g.ht i := by
  rw [fHt,asFrame,fHeight_pack]; exact value g.dht hi

theorem pair_on {E i j : M} (S : M) (hi : i ∈ₘ E) (hj : j ∈ₘ E) :
    fPair (g.asFrame E S) i j = g.pair i j := by
  rw [fPair,asFrame,fRank_pack,value g.pair_code (opairM_mem_prodM.mpr ⟨hi,hj⟩)]
  rw [fstM_opairM,sndM_opairM]

theorem closure_on {E i j k : M} (S : M) (hi : i ∈ₘ E) (hj : j ∈ₘ E) (hk : k ∈ₘ E) :
    fCl (g.asFrame E S) i j k ↔ g.cl i j k := by
  have h := opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hi,hj⟩,hk⟩
  simp only [fCl,asFrame,fClose_pack,mem_sepM,h,true_and,fstM_opairM,sndM_opairM]

variable {ι α : Type} [LinearOrder α] [OrderBot α] {idx : ι → M} {ord : α → M}
    {rat : ℚ → M} {D : Data ι α} {P : Piece ι} {E S : M}

def piece_rep (hi : Function.Injective idx) (rep : RepPiece idx rat (opairM E S) P)
    (car : Carried P.coords P.spectrum) (ht : ∀ i, g.ht (idx i) = ord (D.ht i))
    (pr : ∀ i j, g.pair (idx i) (idx j) = ord (D.pair i j))
    (cl : ∀ i j k, g.cl (idx i) (idx j) (idx k) ↔ k ∈ D.closure i j) :
    FrameRep ord rat (g.asFrame E S) (frame D P) := by
  have coord := rep.2.1
  rw [fstM_opairM] at coord
  have spec := rep.2.2
  rw [sndM_opairM] at spec
  have mem : ∀ i : P.coords, idx i.val ∈ₘ E :=
    fun i => (Set.ext_iff.mp coord _).mpr ⟨_,i.property,rfl⟩
  let lab : P.coords → M := fun i => idx i.val
  have graph : ∀ x ∈ P.spectrum, Graph idx rat x =
      Graph lab rat (pull Subtype.val x) := by
    intro x hx
    ext z
    constructor
    · rintro ⟨i,hx',eq⟩
      have h : i ∈ P.coords := by by_contra hn; exact hx' (car _ hx i hn)
      exact ⟨⟨i,h⟩,hx',eq⟩
    · rintro ⟨i,hx',eq⟩
      exact ⟨i.val,hx',eq⟩
  refine ⟨lab,fun _ _ e => Subtype.ext (hi e),?_,?_,?_,?_,?_⟩
  · intro i
    rw [asFrame,fCoord_pack]
    constructor
    · intro h
      obtain ⟨j,hj,eq⟩ := (Set.ext_iff.mp coord _).mp h
      exact ⟨⟨j,hj⟩,eq⟩
    · rintro ⟨j,rfl⟩
      exact mem j
  · intro i; exact (g.height_on S (mem i)).trans (ht i.val)
  · intro i j; exact (g.pair_on S (mem i) (mem j)).trans (pr i.val j.val)
  · intro i j k
    exact (g.closure_on S (mem i) (mem j) (mem k)).trans (cl i.val j.val k.val)
  · intro v
    rw [asFrame,fSpec_pack,spec]
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨_,⟨x,hx,rfl⟩,he.trans (graph _ hx)⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
      exact ⟨x,hx,he.trans (graph _ hx).symm⟩

#print axioms def_asFrame
#print axioms piece_rep
end FrameInputs
end
end E949.Enc
