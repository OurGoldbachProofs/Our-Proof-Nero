import IsoCode
import IsoBound

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949.Iso
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
    {X : Type*} [AddCommGroup X] [Module ℚ X] (A : Presentation N X)

/-- A rational line oracle refers to internal sets, including the
countable cover of every line. -/
structure Lines (A : Presentation N X) (Q : N → N → Prop) : Prop where
  defQ : Def2 N Q
  spec : ∀ x y : X, Q (A.e x) (A.e y) ↔ ∃ r : ℚ, y = r • x
  small : ∀ x : X, ∃ B : N, CardLeM B (omegaM N) ∧ ∀ r : ℚ, A.e (r • x) ∈ₘ B

/-- Adding one rational direction to an internal subset costs at most a
countable factor. Only the line predicate and addition are used internally. -/
theorem image_line {Q : N → N → Prop} (hq : Lines A Q) (H : N) (sub : H ⊆ₘ A.U)
    (p : X) : ∃ K : N,
      (∀ z, z ∈ₘ K ↔ ∃ a : X, A.e a ∈ₘ H ∧ ∃ r : ℚ, A.e (a + r • p) = z) ∧
      ∀ μ, IsInfCardinalM μ → CardLeM H μ → CardLeM K μ := by
  let C := sepM A.U (Def1.of_def2_left (A.e p) hq.defQ)
  have mem : ∀ u, u ∈ₘ C ↔ ∃ r : ℚ, A.e (r • p) = u := by
    intro u
    rw [show u ∈ₘ C ↔ u ∈ₘ A.U ∧ Q (A.e p) u from mem_sepM _]
    constructor
    · rintro ⟨hu,h⟩
      obtain ⟨x,rfl⟩ := (A.rep u).mp hu
      obtain ⟨r,rfl⟩ := (hq.spec p x).mp h
      exact ⟨r,rfl⟩
    · rintro ⟨r,rfl⟩
      exact ⟨A.mem _,(hq.spec p _).mpr ⟨r,rfl⟩⟩
  have count : CardLeM C (omegaM N) := by
    obtain ⟨B,hb,hall⟩ := hq.small p
    refine cardLeM_trans (cardLeM_of_subM ?_) hb
    intro u hu
    obtain ⟨r,rfl⟩ := (mem u).mp hu
    exact hall r
  let f := fun z : N => A.add (fstM z) (sndM z)
  have hf : DefFn1 N f := DefFn1.comp2 defFn1_fstM defFn1_sndM A.definable
  refine ⟨imageM (H ×ₘ C) hf,?_,?_⟩
  · intro z
    rw [mem_imageM hf]
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_prodM.mp hw
      obtain ⟨x,rfl⟩ := (A.rep a).mp (sub a ha)
      obtain ⟨r,rfl⟩ := (mem b).mp hb
      exact ⟨x,ha,r,by simp only [f,fstM_opairM,sndM_opairM,A.law]⟩
    · rintro ⟨x,hx,r,rfl⟩
      exact ⟨opairM (A.e x) (A.e (r • p)),
        opairM_mem_prodM.mpr ⟨hx,(mem _).mpr ⟨r,rfl⟩⟩,
        by simp only [f,fstM_opairM,sndM_opairM,A.law]⟩
  · intro μ hμ size
    exact cardLeM_trans (projection_bound _ f hf)
      (cardLeM_prod hμ size (cardLeM_trans count (cardLeM_of_subM hμ.2)))

#print axioms image_line
end E949.Iso
