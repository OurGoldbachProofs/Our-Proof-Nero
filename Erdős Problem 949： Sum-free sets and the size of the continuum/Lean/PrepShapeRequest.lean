import PrepShapeTrace
import PrepShapeForbid
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.Enc
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem request_exists {κ F b q j : M} (wf : WellFounded (L_ZFC.Mem (M := M)))
    (s : LimitSpec κ F b) (vq : Valid κ q) (ext : Stronger q b) (hj : j ∈ₘ omegaM M)
    (mono : ∀ i, i ∈ₘ omegaM M → ∀ n, n ∈ₘ omegaM M → i ⊆ₘ n →
      family (F ⬝ₘ i) ⊆ₘ family (F ⬝ₘ n) ∧ topSet (F ⬝ₘ i) ⊆ₘ topSet (F ⬝ₘ n) ∧
      height (F ⬝ₘ i) ⊆ₘ height (F ⬝ₘ n)) :
    ∃ i z : M, i ∈ₘ omegaM M ∧
      encodeRequest j (insideV b q) (insideE b q) z ∈ₘ atStage (fstM (F ⬝ₘ i)) ∧
      (∀ a, a ∈ₘ z → a ∈ₘ nodeCode b ∧ a ≠ topCode b) ∧
      ∀ y, y ∈ₘ sideCode q → sndM y ∈ₘ sndM (topCode b) →
        ∃ a, a ∈ₘ z ∧ (fstM (topCode b) ∩ₘ fstM y) ⊆ₘ fstM a := by
  obtain ⟨z,fz,nodes,cover⟩ := forbid_exists wf s vq ext
  have lz : Later (fun n => ∀ x ∈ members z, x ∈ₘ family (F ⬝ₘ n)) := by
    apply Later.finite ((finite_absolute wf _).mp fz)
    intro x hx
    obtain ⟨i,hi,h⟩ := s.nodes x (nodes x hx).1 (nodes x hx).2
    exact ⟨i,hi,fun n hn sub => (mono i hi n hn sub).1 _ h⟩
  obtain ⟨i,hi,atLater⟩ := (trace_later wf s vq mono).both lz
  obtain ⟨⟨hv,he⟩,hz⟩ := atLater i hi (subM_refl i)
  exact ⟨i,z,hi,request_iff.mpr ⟨hj,hv,he,mem_finSubM.mpr ⟨hz,fz⟩⟩,nodes,cover⟩
#print axioms request_exists
end E949.Prep.Code
