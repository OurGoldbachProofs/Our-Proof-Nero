import Mathlib

open Set

namespace Q473Plus.Cad

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

noncomputable def numberedSheets {n : ℕ} (H : Subgroup G)
    (e : (G ⧸ H) ≃ Fin n) : G →* Equiv.Perm (Fin n) :=
  e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H))

theorem numberedSheets_fix {n : ℕ} (H : Subgroup G)
    (e : (G ⧸ H) ≃ Fin n) (x : G) :
    numberedSheets H e x (e (QuotientGroup.mk 1)) = e (QuotientGroup.mk 1) ↔ x ∈ H := by
  change e (x • e.symm (e (QuotientGroup.mk 1))) = e (QuotientGroup.mk 1) ↔ _
  rw [e.symm_apply_apply, e.apply_eq_iff_eq]
  change (QuotientGroup.mk (x * 1) : G ⧸ H) = QuotientGroup.mk 1 ↔ _
  rw [eq_comm, QuotientGroup.eq, inv_one, one_mul, mul_one]

/-- Numbering the sheets and marking the identity sheet encodes each
open subgroup by a finite table of generator permutations. -/
theorem finite_open_of_index (S : Finset G)
    (hd : Dense (Subgroup.closure (S : Set G) : Set G)) (n : ℕ) (hn : n ≠ 0) :
    {H : Subgroup G | IsOpen (H : Set G) ∧ H.index = n}.Finite := by
  classical
  let X := {H : Subgroup G // IsOpen (H : Set G) ∧ H.index = n}
  let e (H : X) : (G ⧸ H.val) ≃ Fin n := by
    haveI : H.val.FiniteIndex := ⟨H.property.2.symm ▸ hn⟩
    exact Finite.equivFinOfCardEq H.property.2
  let table (H : X) : Fin n × (↥S → Equiv.Perm (Fin n)) :=
    (e H (QuotientGroup.mk 1), fun x => numberedSheets H.val (e H) x.val)
  have sub (H L : X) (ht : table H = table L) : H.val ≤ L.val := by
    have hfix : e H (QuotientGroup.mk 1) = e L (QuotientGroup.mk 1) :=
      congrArg Prod.fst ht
    have he : Set.EqOn (numberedSheets H.val (e H)) (numberedSheets L.val (e L))
        (S : Set G) := fun x hx => congrFun (congrArg Prod.snd ht) ⟨x, hx⟩
    intro x hx
    by_contra h
    have hc : IsClosed (L.val : Set G) := L.val.isClosed_of_isOpen L.property.1
    obtain ⟨y, hmem, hy⟩ := hd.exists_mem_open (H.property.1.inter hc.isOpen_compl)
      ⟨x, hx, h⟩
    have hf := (numberedSheets_fix H.val (e H) y).2 hy.1
    rw [MonoidHom.eqOn_closure he hmem, hfix] at hf
    exact hy.2 ((numberedSheets_fix L.val (e L) y).1 hf)
  have htable : Function.Injective table := by
    intro H L he
    exact Subtype.ext (le_antisymm (sub H L he) (sub L H he.symm))
  exact Set.finite_coe_iff.mp (Finite.of_injective table htable)

end Q473Plus.Cad
