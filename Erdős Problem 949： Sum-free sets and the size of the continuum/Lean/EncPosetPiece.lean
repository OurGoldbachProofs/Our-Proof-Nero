import EncPoset
import EncVector
import HistoryExternal
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Enc
open E949.External E949.Restriction
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    {ι : Type} (idx : ι → M) (rat : ℚ → M)

def RepPiece (p : M) (P : Piece ι) : Prop :=
  p = opairM (fstM p) (sndM p) ∧
  members (fstM p) = idx '' P.coords ∧
  ∀ x : M, x ∈ₘ sndM p ↔ ∃ v ∈ P.spectrum, members x = Graph idx rat v

variable {idx rat} {P Q : Piece ι} {p q : M}

theorem graph_supported (hs : Function.Injective idx)
    {E x : M} {D : Set ι} {v : ι → ℚ}
    (hE : members E = idx '' D) (hx : members x = Graph idx rat v) :
    domM x ⊆ₘ E ↔ Supported D v := by
  constructor
  · intro h i hi
    by_contra hv
    have hm : opairM (idx i) (rat (v i)) ∈ members x := by
      rw [hx]
      exact ⟨i,hv,rfl⟩
    have he : idx i ∈ members E := h _ (mem_domM.mpr ⟨_,hm⟩)
    rw [hE] at he
    obtain ⟨j,hj,eq⟩ := he
    exact hi (hs eq ▸ hj)
  · intro h a ha
    obtain ⟨b,hb⟩ := mem_domM.mp ha
    change opairM a b ∈ members x at hb
    rw [hx] at hb
    obtain ⟨i,hi,eq⟩ := hb
    change a ∈ members E
    rw [hE]
    exact ⟨i,by by_contra hn; exact hi (h i hn),(opairM_inj eq).1.symm⟩

theorem graph_supported_exists (idx : ι → M) (rat : ℚ → M)
    {D : Set ι} {v : ι → ℚ} (fin : D.Finite) (hv : Supported D v) :
    ∃ x, members x = Graph idx rat v := by
  apply (graph_exists idx rat (x := v) _).exists
  exact fin.subset fun i hi => by by_contra h; exact hi (hv i h)

namespace RepPiece
theorem unique (hp : RepPiece idx rat p P) (hq : RepPiece idx rat q P) : p = q := by
  have hf : fstM p = fstM q := extM fun i => Set.ext_iff.mp (hp.2.1.trans hq.2.1.symm) i
  have hs : sndM p = sndM q := extM fun x => (hp.2.2 x).trans (hq.2.2 x).symm
  exact hp.1.trans ((congrArg₂ opairM hf hs).trans hq.1.symm)

theorem mem_iff (hs : Function.Injective idx) (hr : Function.Injective rat)
    (hp : RepPiece idx rat p P) {x : M} {v : ι → ℚ}
    (hx : members x = Graph idx rat v) : x ∈ₘ sndM p ↔ v ∈ P.spectrum := by
  rw [hp.2.2]
  constructor
  · rintro ⟨w,hw,he⟩
    exact graph_injective hs hr (he.symm.trans hx) ▸ hw
  · exact fun hv => ⟨v,hv,hx⟩

theorem carry (hs : Function.Injective idx) (hp : RepPiece idx rat p P)
    (c : Carried P.coords P.spectrum) (x : M) (hx : x ∈ₘ sndM p) :
    domM x ⊆ₘ fstM p := by
  obtain ⟨v,hv,eq⟩ := (hp.2.2 x).mp hx
  exact (graph_supported hs hp.2.1 eq).mpr (c v hv)

theorem nonzero (hs : Function.Injective idx) (hp : RepPiece idx rat p P)
    (h : (0 : ι → ℚ) ∉ P.spectrum) (x : M) (hx : x ∈ₘ sndM p) :
    ¬ domM x ⊆ₘ emptyM M := by
  obtain ⟨v,hv,eq⟩ := (hp.2.2 x).mp hx
  have emp : members (emptyM M) = idx '' (∅ : Set ι) := by
    rw [Set.image_empty]
    exact Set.eq_empty_of_forall_notMem (fun i => notMem_emptyM i)
  intro sub
  have supp := (graph_supported hs emp eq).mp sub
  have he : v = 0 := funext fun i => supp i (Set.notMem_empty i)
  exact h (he ▸ hv)

theorem extends_iff (hs : Function.Injective idx) (hr : Function.Injective rat)
    (hq : RepPiece idx rat q Q) (hp : RepPiece idx rat p P) :
    ExtendsM q p ↔ Extends Q P := by
  constructor
  · intro h
    constructor
    · intro i hi
      have a : idx i ∈ members (fstM p) := hp.2.1.symm ▸ Set.mem_image_of_mem _ hi
      have b : idx i ∈ members (fstM q) := h.1 _ a
      rw [hq.2.1] at b
      obtain ⟨j,hj,e⟩ := b
      exact hs e ▸ hj
    · intro v hv
      obtain ⟨x,hx⟩ := graph_supported_exists idx rat P.finite hv
      rw [← hq.mem_iff hs hr hx,← hp.mem_iff hs hr hx]
      exact h.2 x ((graph_supported hs hp.2.1 hx).mpr hv)
  · intro h
    constructor
    · intro i hi
      change i ∈ members (fstM p) at hi
      change i ∈ members (fstM q)
      rw [hp.2.1] at hi
      rw [hq.2.1]
      exact Set.image_mono h.1 hi
    · intro x hx
      rw [hq.2.2,hp.2.2]
      constructor
      · rintro ⟨v,hv,he⟩
        exact ⟨v,(h.2 v ((graph_supported hs hp.2.1 he).mp hx)).mp hv,he⟩
      · rintro ⟨v,hv,he⟩
        exact ⟨v,(h.2 v ((graph_supported hs hp.2.1 he).mp hx)).mpr hv,he⟩

theorem ple_iff {A V : M} (F : Family A V)
    (hs : Function.Injective idx) (hr : Function.Injective rat)
    (hq : RepPiece idx rat q Q) (hp : RepPiece idx rat p P)
    (qA : q ∈ₘ A) (pA : p ∈ₘ A) :
    ple F.poset q p ↔ Extends Q P :=
  (F.ple_iff qA pA).trans (hq.extends_iff hs hr hp)

#print axioms extends_iff
#print axioms ple_iff
end RepPiece
end E949.Enc
