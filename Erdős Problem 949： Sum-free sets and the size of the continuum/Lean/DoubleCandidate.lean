import EncPosetEnlarge
import EncVectorRestrict
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Double
open E949.Enc E949.External E949.Restriction
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    {ι α : Type} [LinearOrder α] [OrderBot α]
    {idx : ι → M} {rat : ℚ → M} {K : Data ι α} {A κ E Q : M} {f : M → M}

/-- Enlarge each chosen condition by the support of its candidate vector.
The spectrum remains literally the same internal set. -/
theorem candidates (R : RealizesPieces idx rat K A)
    (wf : WellFounded (L_ZFC.Mem (M := M))) (hi : Function.Injective idx)
    (hr : Function.Injective rat) (ki : Set.range idx = members κ)
    (qr : Set.range rat = members Q) (sub : E ⊆ₘ vectors κ Q (rat 0))
    (df : DefFn1 M f) (hf : ∀ x, x ∈ₘ E → f x ∈ₘ A) :
    ∃ g : M → M, DefFn1 M g ∧
      (∀ x, x ∈ₘ E → g x ∈ₘ A ∧ ExtendsM (g x) (f x) ∧ sndM (g x) = sndM (f x)) ∧
      DefFn1 M (fun x => fstM (g x)) ∧
      (∀ x, x ∈ₘ E → IsFiniteM (fstM (g x))) ∧
      (∀ x, x ∈ₘ E → fstM (g x) ⊆ₘ κ) ∧
      (∀ x, x ∈ₘ E → x ∈ₘ finSubM (fstM (g x) ×ₘ Q)) := by
  let g := fun x => opairM (fstM (f x) ∪ₘ domM x) (sndM (f x))
  have dg : DefFn1 M g := ((df.comp defFn1_fstM).comp2 defFn1_domM defFn2_unionM).comp2
    (df.comp defFn1_sndM) defFn2_opairM
  have ga : ∀ x, x ∈ₘ E → g x ∈ₘ A := by
    intro x hx
    obtain ⟨v,hv,graph⟩ := graph_of_vector wf hi hr ki qr (mem_vectors.mp (sub _ hx))
    apply R.enlarge wf ki _ (hf x hx)
    apply mem_finSubM.mpr
    refine ⟨?_,(finite_absolute wf _).mpr ?_⟩
    · intro i h
      change i ∈ members (domM x) at h
      rw [dom_graph graph] at h
      obtain ⟨j,_,rfl⟩ := h
      exact (show idx j ∈ members κ by rw [← ki]; exact ⟨j,rfl⟩)
    · rw [dom_graph graph]
      exact hv.image idx
  refine ⟨g,dg,?_,dg.comp defFn1_fstM,?_,?_,?_⟩
  · intro x hx
    refine ⟨ga x hx,?_⟩
    simp only [g,ExtendsM,fstM_opairM,sndM_opairM]
    exact ⟨⟨fun _ h => mem_unionM.mpr (Or.inl h),fun _ _ => trivial⟩,trivial⟩
  · intro x hx
    obtain ⟨_,rep,_⟩ := (R.codes _).mp (ga x hx)
    exact rep.finite
  · intro x hx
    obtain ⟨_,rep,_⟩ := (R.codes _).mp (ga x hx)
    apply rep.bounded
    intro i
    change idx i ∈ members κ
    rw [← ki]
    exact ⟨i,rfl⟩
  · intro x hx
    have hv := mem_vectors.mp (sub x hx)
    refine mem_finSubM.mpr ⟨?_,hv.1⟩
    intro p hp
    obtain ⟨a,_,b,hb,rfl⟩ := mem_prodM.mp (hv.2.1 p hp)
    refine opairM_mem_prodM.mpr ⟨?_,hb⟩
    simp only [g,fstM_opairM]
    exact mem_unionM.mpr (Or.inr (mem_domM.mpr ⟨b,hp⟩))

theorem mark_nonzero {u a : M} {x : ι →₀ ℚ} (hu : encode idx rat x = u)
    (ha : a ∈ₘ domM u) : ∃ ξ : ι, idx ξ = a ∧ x ξ ≠ 0 := by
  subst u
  change a ∈ members (domM (encode idx rat x)) at ha
  rw [dom_graph (members_encode idx rat x)] at ha
  obtain ⟨ξ,hξ,eq⟩ := ha
  exact ⟨ξ,eq,hξ⟩

#print axioms mark_nonzero
#print axioms candidates
end E949.Double
