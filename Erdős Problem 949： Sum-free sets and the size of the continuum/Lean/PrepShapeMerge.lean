import PrepMorassCompat
import PrepShapeEq
import PrepMatrixCC
import PrepShapeTwin
import PrepMorassRealize
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC] [Countable M]
local notation "T(" p ")" => fstM (topCode p)

theorem merge (wf : WellFounded (L_ZFC.Mem (M := M))) (K : M) : Merge K := by
  intro p q vp vq e d he hd hs same
  have rev : ∀ x, x ∈ₘ T(q) → x ∈ₘ T(p) → (d ⬝ₘ x) = (e ⬝ₘ x) :=
    fun x hq hp => (same x hp hq).symm
  have refl : p = q → Forcing.compat (poset K) p q := by
    rintro rfl
    have hp : p ∈ₘ (poset K).P := mem_poset.mpr (Or.inr vp)
    exact ⟨p,hp,ple_refl _ hp,ple_refl _ hp⟩
  by_cases sub : T(p) ⊆ₘ T(q)
  · exact refl (shape_eq vp vq he hd hs same sub)
  by_cases sup : T(q) ⊆ₘ T(p)
  · exact refl (shape_eq vq vp hd he hs.symm rev sup).symm
  obtain ⟨a,hp⟩ := vp.rep wf
  obtain ⟨b,hq⟩ := vq.rep wf
  obtain ⟨f,hf⟩ := match_of_shape hd hs same
  obtain ⟨g,hg⟩ := match_of_shape he hs.symm rev
  apply twin_compat vp vq hp hq (hf.twin vp vq he hd hs hp hq)
    (hg.twin vq vp hd he hs.symm hq hp)
  · rw [← hp.coords,← hq.coords]; exact sub
  · rw [← hp.coords,← hq.coords]; exact sup

#print axioms merge
end E949.Prep.Code
