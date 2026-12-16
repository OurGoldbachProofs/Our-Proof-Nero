import Mathlib
namespace Q473Plus
open scoped commutatorElement
variable {G : Type*} [Group G]

def errorProduct (B E : Subgroup G)
    (norm : ∀ b ∈ B, ∀ z ∈ E, b*z*b⁻¹ ∈ E) : Subgroup G where
  carrier := {x | ∃ b ∈ B, ∃ z ∈ E, x = b*z}
  one_mem' := ⟨1,B.one_mem,1,E.one_mem,(one_mul _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,z,hz,rfl⟩ ⟨b,hb,w,hw,rfl⟩
    refine ⟨a*b,B.mul_mem ha hb,_,E.mul_mem (norm b⁻¹ (B.inv_mem hb) z hz) hw,?_⟩
    group
  inv_mem' := by
    rintro _ ⟨a,ha,z,hz,rfl⟩
    refine ⟨a⁻¹,B.inv_mem ha,_,norm a ha z⁻¹ (E.inv_mem hz),?_⟩
    group

theorem error_comm_step (B E C F : Subgroup G)
    (norm : ∀ b ∈ B, ∀ z ∈ E, b*z*b⁻¹ ∈ E)
    (next : ∀ b ∈ C, ∀ z ∈ F, b*z*b⁻¹ ∈ F)
    (base : ⁅B,B⁆ ≤ C)
    (stable : ∀ b ∈ B, ∀ z ∈ F, b*z*b⁻¹ ∈ F)
    (mixed : ⁅B,E⁆ ≤ F) (err : ⁅E,E⁆ ≤ F) :
    ⁅errorProduct B E norm,errorProduct B E norm⁆ ≤ errorProduct C F next := by
  have lift (x : G) (hx : x ∈ F) : x ∈ errorProduct C F next :=
    ⟨1,C.one_mem,x,hx,(one_mul _).symm⟩
  apply Subgroup.commutator_le.mpr
  rintro _ ⟨a,ha,z,hz,rfl⟩ _ ⟨b,hb,w,hw,rfl⟩
  have rev : ⁅E,B⁆ ≤ F := by rw [Subgroup.commutator_comm]; exact mixed
  have h1 : ⁅z,b*w⁆ ∈ F := by
    have e : ⁅z,b*w⁆ = ⁅z,b⁆ * (b * ⁅z,w⁆ * b⁻¹) := by
      simp only [commutatorElement_def]; group
    rw [e]
    exact F.mul_mem (rev (Subgroup.commutator_mem_commutator hz hb))
      (stable _ hb _ (err (Subgroup.commutator_mem_commutator hz hw)))
  have e : ⁅a*z,b*w⁆ = (a*⁅z,b*w⁆*a⁻¹) * (⁅a,b⁆ * (b*⁅a,w⁆*b⁻¹)) := by
    simp only [commutatorElement_def]; group
  rw [e]
  exact (errorProduct C F next).mul_mem (lift _ (stable _ ha _ h1))
    ⟨_,base (Subgroup.commutator_mem_commutator ha hb),_,
      stable _ hb _ (mixed (Subgroup.commutator_mem_commutator ha hw)),rfl⟩
end Q473Plus

