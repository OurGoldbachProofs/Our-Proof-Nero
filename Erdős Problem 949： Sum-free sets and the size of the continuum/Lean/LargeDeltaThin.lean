import LargeDeltaIndexed

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Constructible Erdos1127.Cohen Erdos1127.Forcing
open scoped FirstOrder
namespace E949.LargeDelta

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] {κ I : M}

theorem delete_small (reg : IsRegularCardM κ) (unc : omegaM M ∈ₘ κ)
    (size : CardEqM I κ) {X : M} (small : ¬ CardLeM κ X) :
    CardEqM (I \ₘ X) κ := by
  have sub : (I \ₘ X) ⊆ₘ I := fun _ h => (mem_sdiffM.mp h).1
  apply cardLeM_antisymm (cardLeM_trans (cardLeM_of_subM sub) (cardLeM_of_cardEqM size))
  by_contra bad
  have fin : IsFiniteM (pairM X (I \ₘ X)) := by
    have e : pairM X (I \ₘ X) = insertM X (insertM (I \ₘ X) (emptyM M)) := by
      apply extM
      intro z
      rw [mem_pairM,mem_insertM,mem_insertM]
      exact ⟨fun h => h.imp id Or.inl,fun h => h.imp id (fun h' => h'.resolve_right (notMem_emptyM z))⟩
    rw [e]
    exact isFiniteM_insert (isFiniteM_insert isFiniteM_empty)
  have few : ¬ CardLeM κ (pairM X (I \ₘ X)) := fun h =>
    not_cardLeM_of_ord_lt reg.1.1 unc (cardLeM_trans h (cardLeM_omega_of_isFiniteM fin))
  apply small_union reg unc few
  · intro Y hy
    rcases mem_pairM.mp hy with rfl|rfl
    · exact small
    · exact bad
  · apply cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm size))
    apply cardLeM_of_subM
    intro x hx
    by_cases h : x ∈ₘ X
    · exact mem_sUnionM.mpr ⟨X,mem_pairM.mpr (Or.inl rfl),h⟩
    · exact mem_sUnionM.mpr ⟨I \ₘ X,mem_pairM.mpr (Or.inr rfl),mem_sdiffM.mpr ⟨hx,h⟩⟩

/-- Fewer than κ colors admit a homogeneous restriction of size κ. -/
theorem homogeneous (reg : IsRegularCardM κ) (unc : omegaM M ∈ₘ κ)
    (size : CardEqM I κ) {color : M → M} (hc : DefFn1 M color)
    {palette : M} (small : ¬ CardLeM κ palette) (maps : ∀ i, i ∈ₘ I → color i ∈ₘ palette) :
    ∃ J c : M, J ⊆ₘ I ∧ CardEqM J κ ∧ c ∈ₘ palette ∧ ∀ i, i ∈ₘ J → color i = c := by
  have fibers := CH.fiber_def I (P := fun c i => color i = c) hc.swap
  obtain ⟨c,hc',large⟩ := large_class reg unc (cardLeM_of_cardEqM (cardEqM_symm size))
    small fibers (fun i hi => ⟨color i,maps i hi,(mem_sepM _).mpr ⟨hi,rfl⟩⟩)
  let J := sepM I (Def1.of_def2_left c hc.swap)
  have sub : J ⊆ₘ I := fun _ h => ((mem_sepM _).mp h).1
  exact ⟨J,c,sub,cardLeM_antisymm
    (cardLeM_trans (cardLeM_of_subM sub) (cardLeM_of_cardEqM size)) large,
    hc',fun _ h => ((mem_sepM _).mp h).2⟩

/-- A small forbidden set can meet fewer than κ different petals. -/
theorem avoid (reg : IsRegularCardM κ) (unc : omegaM M ∈ₘ κ) (size : CardEqM I κ)
    {f : M → M} (hf : DefFn1 M f) {r : M}
    (ds : ∀ i j, i ∈ₘ I → j ∈ₘ I → i ≠ j → (f i ∩ₘ f j) = r)
    {X : M} (small : ¬ CardLeM κ X) :
    ∃ J, J ⊆ₘ I ∧ CardEqM J κ ∧ ∀ i, i ∈ₘ J → (f i ∩ₘ X) ⊆ₘ r := by
  let meets := fun i x => x ∈ₘ f i ∧ ¬ x ∈ₘ r
  have hm : Def2 M meets := (CH.family_mem_def hf).and (Def2.of_def1_right (Def1.mem_const r).not)
  have hit : Def1 M (fun i => ∃ x, x ∈ₘ X ∧ meets i x) :=
    Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const X)).and hm)
  let B := sepM I hit
  obtain ⟨g,hg,spec⟩ := CH.select_internal B X hm (fun _ h => ((mem_sepM hit).mp h).2)
  have few : ¬ CardLeM κ B := by
    intro big
    have maps : ∀ i, i ∈ₘ B → g i ∈ₘ X := fun i hi => (spec i hi).1
    apply small
    apply cardLeM_trans big
    refine ⟨mkFuncM B hg,isFuncM_mkFuncM hg maps,?_⟩
    intro i hi j hj eq
    rw [appM_mkFuncM hg maps hi,appM_mkFuncM hg maps hj] at eq
    by_contra ne
    apply (spec i hi).2.2
    rw [← ds i j ((mem_sepM hit).mp hi).1 ((mem_sepM hit).mp hj).1 ne]
    exact mem_interM.mpr ⟨(spec i hi).2.1,by rw [eq]; exact (spec j hj).2.1⟩
  refine ⟨I \ₘ B,fun _ h => (mem_sdiffM.mp h).1,delete_small reg unc size few,?_⟩
  intro i hi x hx
  by_contra h
  obtain ⟨hI,hB⟩ := mem_sdiffM.mp hi
  obtain ⟨hxi,hxX⟩ := mem_interM.mp hx
  exact hB ((mem_sepM hit).mpr ⟨hI,x,hxX,hxi,h⟩)

/-- Thinning a group as in R001 §4 preserves the original index cardinal.
The forbidden set may depend on the root chosen by the Δ-system theorem. -/
theorem thin (reg : IsRegularCardM κ) (unc : omegaM M ∈ₘ κ) (size : CardEqM I κ)
    {f : M → M} (hf : DefFn1 M f) (fin : ∀ i, i ∈ₘ I → IsFiniteM (f i))
    (forbidden : M → M) (small : ∀ r, IsFiniteM r → ¬ CardLeM κ (forbidden r))
    {color : M → M} (hc : DefFn1 M color)
    {palette : M} (few : ¬ CardLeM κ palette) (maps : ∀ i, i ∈ₘ I → color i ∈ₘ palette) :
    ∃ J r c : M, J ⊆ₘ I ∧ CardEqM J κ ∧ IsFiniteM r ∧ c ∈ₘ palette ∧
      (∀ i j, i ∈ₘ J → j ∈ₘ J → i ≠ j → (f i ∩ₘ f j) = r) ∧
      ∀ i, i ∈ₘ J → r ⊆ₘ f i ∧ (f i ∩ₘ forbidden r) ⊆ₘ r ∧ color i = c := by
  obtain ⟨A,r,subA,szA,ds⟩ := indexed reg unc size hf fin
  obtain ⟨e,he⟩ := cardEqM_symm szA
  have nat : ∀ n, n ∈ₘ omegaM M → n ∈ₘ κ := reg.1.2
  have z := nat _ mem_omegaM_zero
  have o := nat _ (mem_omegaM_succ mem_omegaM_zero)
  have h0 := appM_mem he.1.1 z
  have h1 := appM_mem he.1.1 o
  have distinct : (e ⬝ₘ emptyM M) ≠ (e ⬝ₘ succOrdM (emptyM M)) := by
    intro eq
    have h := he.1.2 _ z _ o eq
    exact notMem_emptyM _ (h.symm ▸ (show emptyM M ∈ₘ succOrdM (emptyM M) from mem_succOrdM.mpr (.inl rfl)))
  have inside : ∀ i, i ∈ₘ A → r ⊆ₘ f i := by
    intro i hi
    obtain ⟨j,hj,ne⟩ : ∃ j, j ∈ₘ A ∧ i ≠ j := by
      by_cases h : i = (e ⬝ₘ emptyM M)
      · exact ⟨_,h1,h.symm ▸ distinct⟩
      · exact ⟨_,h0,h⟩
    rw [← ds i j hi hj ne]
    exact fun x hx => (mem_interM.mp hx).1
  have fr := isFiniteM_of_subM (inside _ h0) (fin _ (subA _ h0))
  obtain ⟨B,subB,szB,hB⟩ := avoid reg unc szA hf ds (small r fr)
  obtain ⟨J,c,subJ,szJ,cp,hJ⟩ := homogeneous reg unc szB hc few
    (fun i hi => maps i (subA _ (subB _ hi)))
  have ja := subM_trans subJ subB
  exact ⟨J,r,c,subM_trans ja subA,szJ,fr,cp,
    fun i j hi hj => ds i j (ja _ hi) (ja _ hj),
    fun i hi => ⟨inside i (ja _ hi),hB i (subJ _ hi),hJ i hi⟩⟩

#print axioms thin
end E949.LargeDelta
