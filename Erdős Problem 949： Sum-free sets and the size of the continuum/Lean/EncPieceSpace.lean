import EncAddDomain
import EncPosetPiece
import EncAffineImage
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder Classical
namespace E949.Enc
open E949.External E949.Restriction
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] {ι : Type}
    {idx : ι → M} {P : Piece ι} {K E S : M} {n : ℕ}

noncomputable def pieceEnum (hi : Function.Injective idx)
    (he : idx '' P.coords = members E) (a : Fin n ≃ P.coords) : Fin n ≃ members E :=
  a.trans (Equiv.ofBijective
    (fun i : P.coords => (⟨idx i.val, (Set.ext_iff.mp he _).mp ⟨_,i.property,rfl⟩⟩ : members E))
    ⟨fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)), by
      rintro ⟨m,hm⟩
      obtain ⟨i,hc,rfl⟩ := (Set.ext_iff.mp he _).mpr hm
      exact ⟨⟨i,hc⟩,rfl⟩⟩)

theorem pieceEnum_val (hi : Function.Injective idx)
    (he : idx '' P.coords = members E) (a : Fin n ≃ P.coords) (j : Fin n) :
    enumIdx (pieceEnum hi he a) j = idx (a j).val := rfl

theorem graph_pull (r : ℚ → M) (a : Fin n ≃ P.coords) (e : Fin n ≃ members E)
    (matchIdx : ∀ j, enumIdx e j = idx (a j).val)
    {v : ι → ℚ} (hv : Supported P.coords v) :
    Graph (enumIdx e) r (pull a (pull Subtype.val v)) = Graph idx r v := by
  ext p
  constructor
  · rintro ⟨j,hj,eq⟩
    exact ⟨(a j).val,hj,by rw [matchIdx] at eq; exact eq⟩
  · rintro ⟨i,hx,eq⟩
    have hm : i ∈ P.coords := Classical.byContradiction fun h => hx (hv i h)
    obtain ⟨j,hj⟩ := a.surjective ⟨i,hm⟩
    refine ⟨j,?_,?_⟩
    · simpa only [pull,hj] using hx
    · simpa only [pull,matchIdx,hj] using eq

variable (F : CompleteOrderedFieldM M) (wf : WellFounded (L_ZFC.Mem (M := M)))

theorem repPiece_iff (hi : Function.Injective idx)
    (he : idx '' P.coords = members E) (sub : E ⊆ₘ K)
    (car : Carried P.coords P.spectrum) (a : Fin n ≃ P.coords) (e : Fin n ≃ members E)
    (matchIdx : ∀ j, enumIdx e j = idx (a j).val) :
    RepPiece idx (rat F) (opairM E S) P ↔
      S ⊆ₘ vectors E (ratSetM F) (rat F 0) ∧
      decode (finitePresentation F wf e sub) S = pull a '' (pull Subtype.val '' P.spectrum) := by
  let A := finitePresentation F wf e sub
  have val : ∀ v ∈ P.spectrum, members (A.e (pull a (pull Subtype.val v))) = Graph idx (rat F) v :=
    fun v hv => (finiteGraph F e _).trans (graph_pull (rat F) a e matchIdx (car v hv))
  simp only [RepPiece,fstM_opairM,sndM_opairM,he,true_and]
  constructor
  · intro rep
    constructor
    · intro x hx
      obtain ⟨v,hv,eq⟩ := (rep x).mp hx
      exact (A.rep x).mpr ⟨_, graph_unique idx (rat F) (val _ hv) eq⟩
    · ext y
      change A.e y ∈ₘ S ↔ _
      constructor
      · intro hy
        obtain ⟨v,hv,eq⟩ := (rep _).mp hy
        exact ⟨_,⟨v,hv,rfl⟩,A.inj (graph_unique idx (rat F) (val _ hv) eq)⟩
      · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
        exact (rep _).mpr ⟨v,hv,val _ hv⟩
  · rintro ⟨inside,hdec⟩ x
    constructor
    · intro hx
      obtain ⟨y,rfl⟩ := (A.rep x).mp (inside _ hx)
      have hy : y ∈ decode (finitePresentation F wf e sub) S := hx
      rw [hdec] at hy
      obtain ⟨_,⟨v,hv,rfl⟩,rfl⟩ := hy
      exact ⟨v,hv,val _ hv⟩
    · rintro ⟨v,hv,eq⟩
      have h : pull a (pull Subtype.val v) ∈ decode (finitePresentation F wf e sub) S := by
        rw [hdec]; exact ⟨_,⟨v,hv,rfl⟩,rfl⟩
      rw [graph_unique idx (rat F) eq (val _ hv)]
      exact h

include wf in
theorem repPiece_exists (hi : Function.Injective idx) (ki : Set.range idx = members K)
    (sub : E ⊆ₘ K) (fin : IsFiniteM E) (inside : S ⊆ₘ vectors E (ratSetM F) (rat F 0)) :
    ∃ P : Piece ι, Carried P.coords P.spectrum ∧ RepPiece idx (rat F) (opairM E S) P := by
  let D := idx ⁻¹' members E
  let T := {v : ι → ℚ | ∃ x : M, x ∈ₘ S ∧ members x = Graph idx (rat F) v}
  have hf : D.Finite := ((finite_absolute wf E).mp fin).preimage hi.injOn
  have hD : members E = idx '' D := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,rfl⟩ := (Set.ext_iff.mp ki _).mpr (sub z hz)
      exact ⟨i,hz,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact hi
  refine ⟨⟨D,hf,T⟩,?_,?_⟩
  · rintro v ⟨x,hx,eq⟩
    exact (graph_supported hi hD eq).mp ((vectors_domain _ _ sub).mp (inside x hx)).2
  · simp only [RepPiece,fstM_opairM,sndM_opairM,hD,true_and]
    intro x
    constructor
    · intro hx
      have mem := ((vectors_domain _ _ sub).mp (inside x hx)).1
      obtain ⟨v,hv⟩ := (vectors_iff wf hi (rat_inj F) ki (rat_range F wf) _).mp mem
      have eq : members x = Graph idx (rat F) v := hv ▸ members_encode idx (rat F) v
      exact ⟨v,⟨x,hx,eq⟩,eq⟩
    · rintro ⟨v,⟨y,hy,eq⟩,he⟩
      rw [graph_unique idx (rat F) he eq]
      exact hy

#print axioms repPiece_iff
#print axioms repPiece_exists
end E949.Enc
