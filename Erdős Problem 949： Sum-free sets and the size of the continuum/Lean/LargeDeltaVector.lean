import LargeDeltaGroup
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Constructible Erdos1127.Cohen Erdos1127.Forcing
open scoped FirstOrder

namespace E949.LargeDelta
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- Internal vector codes are finite graphs with their zero entries omitted.
Over a finite root and a countable coefficient set there are only countably
many such codes. No external bound on the length of the graphs is needed. -/
theorem root_vectors {I Q r : M} (count : CardLeM Q (omegaM M)) (fin : IsFiniteM r)
    {v : M → M} (hv : DefFn1 M v) (inj : ∀ i j, i ∈ₘ I → j ∈ₘ I → v i = v j → i = j) :
    CardLeM (sepM I (Def1.comp_fn hv (Def1.mem_const (finSubM (r ×ₘ Q))))) (omegaM M) := by
  have inf : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal,subM_refl _⟩
  let X := finSubM (r ×ₘ Q)
  let D := sepM I (Def1.comp_fn hv (Def1.mem_const X))
  have maps : ∀ i, i ∈ₘ D → v i ∈ₘ X := fun _ h => ((mem_sepM _).mp h).2
  have sub : D ⊆ₘ I := fun _ h => ((mem_sepM _).mp h).1
  refine cardLeM_trans ?_
    (cardLeM_finSubM inf (cardLeM_prod inf (cardLeM_omega_of_isFiniteM fin) count))
  refine ⟨mkFuncM D hv,isFuncM_mkFuncM hv maps,?_⟩
  intro i hi j hj eq
  rw [appM_mkFuncM hv maps hi,appM_mkFuncM hv maps hj] at eq
  exact inj i j (sub _ hi) (sub _ hj) eq

/-- Any graph on a branch which is not coded over its root has an
entry on a private coordinate of that branch. -/
theorem private_entry {A r Q X : M} (graph : A ∈ₘ finSubM (X ×ₘ Q))
    (outside : ¬ A ∈ₘ finSubM (r ×ₘ Q)) :
    ∃ j q, j ∈ₘ X ∧ ¬ j ∈ₘ r ∧ q ∈ₘ Q ∧ opairM j q ∈ₘ A := by
  by_contra none
  obtain ⟨sub,fin⟩ := mem_finSubM.mp graph
  apply outside
  refine mem_finSubM.mpr ⟨?_,fin⟩
  intro p hp
  obtain ⟨j,hj,q,hq,rfl⟩ := mem_prodM.mp (sub _ hp)
  refine opairM_mem_prodM.mpr ⟨?_,hq⟩
  by_contra h
  exact none ⟨j,q,hj,h,hq,hp⟩

/-- Group thinning specialized to distinct candidate vectors. Colors may
record the first private nonzero coefficient, as they are evaluated only
after root-supported vectors and forbidden petals have been removed. -/
theorem vector_group {κ I Q : M} (reg : IsRegularCardM κ) (unc : omegaM M ∈ₘ κ)
    (size : CardEqM I κ) {f : M → M} (hf : DefFn1 M f)
    (fin : ∀ i, i ∈ₘ I → IsFiniteM (f i)) (count : CardLeM Q (omegaM M))
    {v : M → M} (hv : DefFn1 M v) (inj : ∀ i j, i ∈ₘ I → j ∈ₘ I → v i = v j → i = j)
    (graph : ∀ i, i ∈ₘ I → v i ∈ₘ finSubM (f i ×ₘ Q))
    (forbidden palette : M → M) (color : M → M → M)
    (sf : ∀ r, IsFiniteM r → ¬ CardLeM κ (forbidden r))
    (sp : ∀ r, IsFiniteM r → ¬ CardLeM κ (palette r))
    (hc : ∀ r, IsFiniteM r → DefFn1 M (color r))
    (maps : ∀ r, IsFiniteM r → ∀ i, i ∈ₘ I → r ⊆ₘ f i →
      (∃ j q, j ∈ₘ f i ∧ ¬ j ∈ₘ r ∧ q ∈ₘ Q ∧ opairM j q ∈ₘ v i) →
      (f i ∩ₘ forbidden r) ⊆ₘ r → color r i ∈ₘ palette r) :
    ∃ J r c : M, J ⊆ₘ I ∧ CardEqM J κ ∧ IsFiniteM r ∧ c ∈ₘ palette r ∧
      (∀ i j, i ∈ₘ J → j ∈ₘ J → i ≠ j → (f i ∩ₘ f j) = r) ∧
      ∀ i, i ∈ₘ J → r ⊆ₘ f i ∧
        (∃ j q, j ∈ₘ f i ∧ ¬ j ∈ₘ r ∧ q ∈ₘ Q ∧ opairM j q ∈ₘ v i) ∧
        (f i ∩ₘ forbidden r) ⊆ₘ r ∧ color r i = c := by
  let discard := fun r => sepM I (Def1.comp_fn hv (Def1.mem_const (finSubM (r ×ₘ Q))))
  have sd : ∀ r, IsFiniteM r → ¬ CardLeM κ (discard r) :=
    fun _ hr h => not_cardLeM_of_ord_lt reg.1.1 unc (cardLeM_trans h (root_vectors count hr hv inj))
  have mark : ∀ r i, i ∈ₘ I → ¬ i ∈ₘ discard r →
      ∃ j q, j ∈ₘ f i ∧ ¬ j ∈ₘ r ∧ q ∈ₘ Q ∧ opairM j q ∈ₘ v i := by
    intro r i hi h
    exact private_entry (graph i hi) (fun bad => h ((mem_sepM _).mpr ⟨hi,bad⟩))
  obtain ⟨J,r,c,sub,sz,fr,cp,ds,part⟩ := group reg unc size hf fin discard forbidden palette color
    sd sf sp hc (fun r hr i hi si h => maps r hr i hi si (mark r i hi h))
  refine ⟨J,r,c,sub,sz,fr,cp,ds,?_⟩
  intro i hi
  obtain ⟨si,h,rest⟩ := part i hi
  exact ⟨si,mark r i (sub i hi) h,rest⟩

#print axioms root_vectors
#print axioms private_entry
#print axioms vector_group
end E949.LargeDelta
