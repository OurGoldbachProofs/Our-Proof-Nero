import EncFrame
import EncDef
import RankTrigger
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open E949.Restriction.Padding E949.Ranked E949.History
open scoped FirstOrder
namespace E949.Enc
noncomputable section
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {α : Type} [LinearOrder α] [OrderBot α] {ord : α → M} {rat : ℚ → M} {a : M} {X : Frame α}

def lowDom (a D j : M) : Prop :=
  fHt a j ≠ emptyM M ∧ (∀ i, i ∈ₘ D → fHt a i ∈ₘ fHt a j) ∧
    ∀ i k, i ∈ₘ D → k ∈ₘ D → i ≠ k → fPair a i k ∈ₘ fHt a j

private theorem htF {f g : M → M} (h : DefFn1 M f) (k : DefFn1 M g) :
    DefFn1 M (fun t => fHt (f t) (g t)) :=
  DefFn1.comp2 (h := appM) ((h.comp defFn1_sndM).comp defFn1_fstM) k defFn2_appM

private theorem pairF {f g u : M → M} (h : DefFn1 M f) (k : DefFn1 M g) (m : DefFn1 M u) :
    DefFn1 M (fun t => fPair (f t) (g t) (u t)) :=
  DefFn1.comp2 (((h.comp defFn1_sndM).comp defFn1_sndM).comp defFn1_fstM)
    (DefFn1.comp2 k m defFn2_opairM) defFn2_appM

theorem def_lowDom : Def3 M lowDom := by
  apply curry₃
  unfold lowDom
  repeat' first
    | exact Def1.false
    | apply DefFn1.comp2 _ _ defFn2_opairM
    | apply Def1.and
    | apply all_def
    | apply Def1.imp
    | apply Def1.not
    | apply comp₂ Def2.mem
    | apply DefFn1.eq_fn
    | apply htF
    | apply pairF
    | apply DefFn1.comp _ defFn1_fstM
    | apply DefFn1.comp _ defFn1_sndM
    | exact id_def
    | exact DefFn1.const _

theorem mem_dom_graph {ι : Type} {idx : ι → M} {v : M} {x : ι → ℚ}
    (_inj : Function.Injective idx) (h : members v = Graph idx rat x) (i : M) :
    i ∈ₘ domM v ↔ ∃ k, x k ≠ 0 ∧ idx k = i := by
  rw [mem_domM]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨k,hk,he⟩ := (Set.ext_iff.mp h _).mp hy
    exact ⟨k,hk,(opairM_inj he).1.symm⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨rat (x k),(Set.ext_iff.mp h _).mpr ⟨k,hk,rfl⟩⟩

private theorem below {ι : Type} (u : Finset ι) (f : ι → α) {b : α} (hb : ⊥ < b)
    (h : ∀ i ∈ u, f i < b) : u.sup f < b := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using hb
  | @insert i u hi ih =>
    rw [Finset.sup_insert]
    exact sup_lt_iff.mpr ⟨h i (Finset.mem_insert_self _ _), ih (fun j hj => h _ (Finset.mem_insert_of_mem hj))⟩

theorem lowDom_iff (r : FrameRep ord rat a X) (lo : ∀ i j, ord i ∈ₘ ord j ↔ i < j)
    (zero : ord ⊥ = emptyM M) {D : M} {u : Finset X.coord}
    (h : ∀ i : M, i ∈ₘ D ↔ ∃ k ∈ u, r.lab k = i) (j : X.coord) :
    lowDom a D (r.lab j) ↔ rank X.ht X.pair u < X.ht j := by
  unfold lowDom
  rw [r.height]
  constructor
  · rintro ⟨hn,h₁,h₂⟩
    have hb : ⊥ < X.ht j := bot_lt_iff_ne_bot.mpr (fun e => hn ((congrArg ord e).trans zero))
    apply sup_lt_iff.mpr
    constructor
    · apply below _ _ hb
      intro i hi
      apply (lo _ _).mp
      rw [← r.height]
      exact h₁ _ ((h _).mpr ⟨i,hi,rfl⟩)
    · apply below _ _ hb
      intro i hi
      apply below _ _ hb
      intro k hk
      split
      · exact hb
      · rename_i ne
        apply (lo _ _).mp
        rw [← r.pair]
        exact h₂ _ _ ((h _).mpr ⟨i,hi,rfl⟩) ((h _).mpr ⟨k,hk,rfl⟩) (r.inj.ne ne)
  · intro hl
    refine ⟨?_,?_,?_⟩
    · intro he
      have hm := (lo _ _).mpr (lt_of_le_of_lt bot_le hl)
      rw [he] at hm
      exact notMem_emptyM _ hm
    · intro i hi
      obtain ⟨k,hk,rfl⟩ := (h i).mp hi
      rw [r.height,lo]
      exact (ht_le_rank X.ht X.pair hk).trans_lt hl
    · intro i k hi hk ne
      obtain ⟨x,hx,rfl⟩ := (h i).mp hi
      obtain ⟨y,hy,rfl⟩ := (h k).mp hk
      rw [r.pair,lo]
      exact (pair_le_rank X.ht X.pair hx hy (fun e => ne (congrArg r.lab e))).trans_lt hl
#print axioms lowDom_iff
end
end E949.Enc
