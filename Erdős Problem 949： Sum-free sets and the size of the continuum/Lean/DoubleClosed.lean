import DoubleInput
import EncDef
import CHRequests

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Cohen E949.Enc
open scoped FirstOrder
namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable (κ : M) {cover : M → M → M → Prop} (hc : Def3 M cover)

private theorem edge_def (h : Def3 M cover) :
    Def2 M (fun p z => fstM p ∈ₘ κ ∧ sndM p ∈ₘ κ ∧
      fstM p ≠ sndM p ∧ cover (fstM p) (sndM p) z) := by
  apply curry₂
  have a := (defFn1_fstM (M := M)).comp defFn1_fstM
  have b := (defFn1_fstM (M := M)).comp defFn1_sndM
  exact (Def1.comp_fn a (Def1.mem_const κ)).and ((Def1.comp_fn b (Def1.mem_const κ)).and
    ((comp₂ Def2.eq a b).not.and (comp₃ h a b defFn1_sndM)))

noncomputable def coverTable (p : M) : M :=
  sepM κ (Def1.of_def2_left p (edge_def κ hc))

theorem defCoverTable : DefFn1 M (coverTable κ hc) :=
  CH.fiber_def κ (edge_def κ hc)

theorem mem_coverTable {a b z : M} :
    z ∈ₘ coverTable κ hc (opairM a b) ↔
      z ∈ₘ κ ∧ a ∈ₘ κ ∧ b ∈ₘ κ ∧ a ≠ b ∧ cover a b z := by
  unfold coverTable
  rw [mem_sepM]
  simp only [fstM_opairM,sndM_opairM]

/-- Root closure uses only distinct pairs of coordinates from κ. A branch
outside κ is allowed as input, but only its coordinates inside κ contribute
new elements. -/
noncomputable def closed (r : M) : M :=
  LargeDelta.rootClosure (defCoverTable κ hc) r

theorem defClosed : DefFn1 M (closed κ hc) := by
  have hp : DefFn1 M (fun r => r ×ₘ r) :=
    CHStage.product_def (A := fun r => r) (B := fun r => r) Def2.eq Def2.eq
  exact DefFn1.comp2 (f := fun r => r)
    (g := fun r => sUnionM (imageM (r ×ₘ r) (defCoverTable κ hc))) Def2.eq
    ((hp.comp (CHStage.image_def (defCoverTable κ hc))).comp defFn1_sUnionM) defFn2_unionM

theorem mono : ∀ r t, r ⊆ₘ t → closed κ hc r ⊆ₘ closed κ hc t :=
  fun _ _ sub => LargeDelta.rootClosure_mono _ sub

theorem mem_closed_full {r z : M} :
    z ∈ₘ closed κ hc r ↔ z ∈ₘ r ∨
      ∃ a b, a ∈ₘ r ∧ b ∈ₘ r ∧ z ∈ₘ κ ∧ a ∈ₘ κ ∧ b ∈ₘ κ ∧ a ≠ b ∧ cover a b z := by
  simp only [closed,LargeDelta.mem_rootClosure,mem_coverTable]

theorem mem_closed {r z : M} (hr : r ⊆ₘ κ) (hz : z ∈ₘ κ) :
    z ∈ₘ closed κ hc r ↔ z ∈ₘ r ∨ ∃ a b, a ∈ₘ r ∧ b ∈ₘ r ∧ a ≠ b ∧ cover a b z := by
  rw [mem_closed_full]
  constructor
  · rintro (h | ⟨a,b,ha,hb,_,_,_,ne,hc'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a,b,ha,hb,ne,hc'⟩
  · rintro (h | ⟨a,b,ha,hb,ne,hc'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a,b,ha,hb,hz,hr a ha,hr b hb,ne,hc'⟩

theorem closed_sub {r : M} (hr : r ⊆ₘ κ) : closed κ hc r ⊆ₘ κ := by
  intro z hz
  rcases (mem_closed_full κ hc).mp hz with h|⟨_,_,_,_,h,_⟩
  · exact hr z h
  · exact h

theorem cc (count : ∀ a, a ∈ₘ κ → ∀ b, b ∈ₘ κ → a ≠ b →
    ∃ B : M, CardLeM B (omegaM M) ∧ ∀ z, z ∈ₘ κ → cover a b z → z ∈ₘ B) :
    ∀ r, IsFiniteM r → CardLeM (closed κ hc r) (omegaM M) := by
  intro r hr
  apply LargeDelta.rootClosure_countable (defCoverTable κ hc) (cardLeM_omega_of_isFiniteM hr)
  intro a b _ _
  by_cases h : a ∈ₘ κ ∧ b ∈ₘ κ ∧ a ≠ b
  · obtain ⟨B,small,inside⟩ := count a h.1 b h.2.1 h.2.2
    apply cardLeM_trans _ small
    apply cardLeM_of_subM
    intro z hz
    obtain ⟨hk,_,_,_,hc'⟩ := (mem_coverTable κ hc).mp hz
    exact inside z hk hc'
  · apply cardLeM_of_subM
    intro z hz
    obtain ⟨_,ha,hb,ne,_⟩ := (mem_coverTable κ hc).mp hz
    exact (h ⟨ha,hb,ne⟩).elim

theorem covers {ι : Type*} {idx : ι → M} {closure : ι → ι → Set ι}
    (inj : Function.Injective idx) (bound : ∀ a, idx a ∈ₘ κ)
    (read : ∀ i j, i ≠ j → ∀ z ∈ closure i j, cover (idx i) (idx j) (idx z)) :
    ∀ r, IsFiniteM r → ∀ i j, idx i ∈ₘ r → idx j ∈ₘ r → i ≠ j →
      ∀ z ∈ closure i j, idx z ∈ₘ closed κ hc r := by
  intro r _ i j hi hj ne z hz
  exact (mem_closed_full κ hc).mpr (Or.inr
    ⟨idx i,idx j,hi,hj,bound z,bound i,bound j,fun h => ne (inj h),read i j ne z hz⟩)

#print axioms covers
#print axioms defClosed
#print axioms mono
#print axioms cc
#print axioms mem_closed
end E949.Double
