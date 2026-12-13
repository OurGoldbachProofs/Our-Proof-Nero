import LargeDeltaThin
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Constructible Erdos1127.Cohen Erdos1127.Forcing
open scoped FirstOrder
namespace E949.LargeDelta
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- The table acts on ordered pairs of coordinates. Assign the empty set
to diagonal pairs when the table is specified only on distinct pairs. -/
noncomputable def rootClosure {table : M → M} (definable : DefFn1 M table) (r : M) : M :=
  r ∪ₘ sUnionM (imageM (r ×ₘ r) definable)

variable {table : M → M} (definable : DefFn1 M table)

theorem mem_rootClosure {r z : M} :
    z ∈ₘ rootClosure definable r ↔
      z ∈ₘ r ∨ ∃ a b, a ∈ₘ r ∧ b ∈ₘ r ∧ z ∈ₘ table (opairM a b) := by
  rw [rootClosure,mem_unionM,mem_sUnionM]
  constructor
  · rintro (hr | ⟨X,hX,hz⟩)
    · exact Or.inl hr
    obtain ⟨p,hp,rfl⟩ := (mem_imageM definable).mp hX
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prodM.mp hp
    exact Or.inr ⟨a,b,ha,hb,hz⟩
  · rintro (hr | ⟨a,b,ha,hb,hz⟩)
    · exact Or.inl hr
    exact Or.inr ⟨_,(mem_imageM definable).mpr
      ⟨opairM a b,opairM_mem_prodM.mpr ⟨ha,hb⟩,rfl⟩,hz⟩

theorem rootClosure_mono {r s : M} (sub : r ⊆ₘ s) :
    rootClosure definable r ⊆ₘ rootClosure definable s := by
  intro z h
  rw [mem_rootClosure] at h ⊢
  rcases h with h | ⟨a,b,ha,hb,hz⟩
  · exact Or.inl (sub _ h)
  · exact Or.inr ⟨a,b,sub _ ha,sub _ hb,hz⟩

theorem rootClosure_countable {r : M} (small : CardLeM r (omegaM M))
    (count : ∀ a b, a ∈ₘ r → b ∈ₘ r → CardLeM (table (opairM a b)) (omegaM M)) :
    CardLeM (rootClosure definable r) (omegaM M) := by
  have inf : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal,subM_refl _⟩
  refine cardLeM_union inf small (cardLeM_sUnion inf
    (cardLeM_trans (cardLeM_imageM (r ×ₘ r) definable) (cardLeM_prod inf small small)) ?_)
  intro X hx
  obtain ⟨p,hp,rfl⟩ := (mem_imageM definable).mp hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_prodM.mp hp
  exact count a b ha hb

theorem small_binary_union {κ A B : M} (reg : IsRegularCardM κ) (unc : omegaM M ∈ₘ κ)
    (ha : ¬ CardLeM κ A) (hb : ¬ CardLeM κ B) : ¬ CardLeM κ (A ∪ₘ B) := by
  have fin : IsFiniteM (pairM A B) := by
    have e : pairM A B = insertM A (insertM B (emptyM M)) := by
      apply extM
      intro z
      rw [mem_pairM,mem_insertM,mem_insertM]
      exact ⟨fun h => h.imp id Or.inl,fun h => h.imp id (fun h' => h'.resolve_right (notMem_emptyM z))⟩
    rw [e]
    exact isFiniteM_insert (isFiniteM_insert isFiniteM_empty)
  have few : ¬ CardLeM κ (pairM A B) := fun h =>
    not_cardLeM_of_ord_lt reg.1.1 unc (cardLeM_trans h (cardLeM_omega_of_isFiniteM fin))
  apply small_union reg unc few
  intro Y hy
  rcases mem_pairM.mp hy with rfl | rfl <;> assumption

theorem forbidden_small {κ L r : M} (reg : IsRegularCardM κ) (unc : omegaM M ∈ₘ κ)
    (low : ¬ CardLeM κ L) (fin : IsFiniteM r)
    (count : ∀ a b, a ∈ₘ r → b ∈ₘ r → CardLeM (table (opairM a b)) (omegaM M)) :
    ¬ CardLeM κ (L ∪ₘ rootClosure definable r) :=
  small_binary_union reg unc low (fun big => not_cardLeM_of_ord_lt reg.1.1 unc
    (cardLeM_trans big (rootClosure_countable definable (cardLeM_omega_of_isFiniteM fin) count)))

/-- Petal avoidance at each tier implies avoidance at the common root. -/
theorem two_tier {R T A : M} (sub : R ⊆ₘ T)
    (leaf : (A ∩ₘ rootClosure definable T) ⊆ₘ T)
    (group : (T ∩ₘ rootClosure definable R) ⊆ₘ R) :
    (A ∩ₘ rootClosure definable R) ⊆ₘ R := by
  intro z hz
  obtain ⟨ha,hr⟩ := mem_interM.mp hz
  exact group _ (mem_interM.mpr
    ⟨leaf _ (mem_interM.mpr ⟨ha,rootClosure_mono definable sub _ hr⟩),hr⟩)

#print axioms forbidden_small
#print axioms two_tier
end E949.LargeDelta
