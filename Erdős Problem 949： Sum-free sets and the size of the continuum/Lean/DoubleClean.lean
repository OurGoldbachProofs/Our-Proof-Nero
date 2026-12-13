import LargeDeltaThin
import CHStage
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Constructible Erdos1127.Cohen Erdos1127.Forcing
open scoped FirstOrder

namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- The union of at most ω₁ finite roots has internal size at most ω₁. -/
theorem roots_bound {I : M} {root : M → M} (defRoot : DefFn1 M root)
    (indices : I ⊆ₘ succCardM (omegaM M))
    (finiteRoot : ∀ i, i ∈ₘ I → IsFiniteM (root i)) :
    CardLeM (sUnionM (imageM I defRoot)) (succCardM (omegaM M)) := by
  have inf : IsInfCardinalM (succCardM (omegaM M)) :=
    (succCardM_isRegular ⟨omegaM_isCardinal,subM_refl _⟩).1
  apply cardLeM_sUnion inf (CHStage.image_bound defRoot (cardLeM_of_subM indices))
  intro X hx
  obtain ⟨i,hi,rfl⟩ := (mem_imageM defRoot).mp hx
  exact cardLeM_trans (cardLeM_omega_of_isFiniteM (finiteRoot i hi)) (cardLeM_of_subM inf.2)

/-- Canonical thinning by separation. The bound uses one group at a time,
so no uniform upper bound on the size of the groups is needed. -/
theorem clean_groups {I : M} {size group root branch : M → M}
    (_defSize : DefFn1 M size) (defGroup : DefFn1 M group) (defRoot : DefFn1 M root)
    (defBranch : DefFn1 M branch)
    (indices : I ⊆ₘ succCardM (omegaM M))
    (reg : ∀ i, i ∈ₘ I → IsRegularCardM (size i))
    (large : ∀ i, i ∈ₘ I → succCardM (omegaM M) ∈ₘ size i)
    (card : ∀ i, i ∈ₘ I → CardEqM (group i) (size i))
    (finiteRoot : ∀ i, i ∈ₘ I → IsFiniteM (root i))
    (delta : ∀ i, i ∈ₘ I → ∀ x y, x ∈ₘ group i → y ∈ₘ group i → x ≠ y →
      branch x ∩ₘ branch y = root i) :
    ∃ clean : M → M, DefFn1 M clean ∧
      ∀ i, i ∈ₘ I → clean i ⊆ₘ group i ∧ CardEqM (clean i) (size i) ∧
        ∀ x, x ∈ₘ clean i → (branch x ∩ₘ sUnionM (imageM I defRoot)) ⊆ₘ root i := by
  let X := sUnionM (imageM I defRoot)
  have valid : Def2 M (fun i x => (branch x ∩ₘ X) ⊆ₘ root i) := by
    have h := Def2.all_of_def3 (((Def3.of_def2_12 (CH.family_mem_def defBranch)).and
      (Def3.of_def1_2 (Def1.mem_const X))).imp (Def3.of_def2_02 (CH.family_mem_def defRoot)))
    apply h.iff_of_equiv
    intro i x
    exact ⟨fun h a ha => h a (mem_interM.mp ha),fun h a ha => h a (mem_interM.mpr ha)⟩
  let clean := fun i : M => sepM (group i) (Def1.of_def2_left i valid)
  have spec : ∀ i x : M, x ∈ₘ clean i ↔ x ∈ₘ group i ∧ (branch x ∩ₘ X) ⊆ₘ root i :=
    fun i _ => mem_sepM (Def1.of_def2_left i valid)
  have defClean : DefFn1 M clean := by
    apply Def2.iff_of_equiv (R := fun i Y =>
      ∀ x, x ∈ₘ Y ↔ x ∈ₘ group i ∧ (branch x ∩ₘ X) ⊆ₘ root i)
    · intro i Y
      exact ⟨fun h => extM fun x => (spec i x).trans (h x).symm,fun h x => by rw [← h]; exact spec i x⟩
    · exact Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).iff
        (Def3.of_def2_02 ((CH.family_mem_def defGroup).and valid)))
  refine ⟨clean,defClean,?_⟩
  intro i hi
  have sub : clean i ⊆ₘ group i := fun x hx => ((spec i x).mp hx).1
  have few : ¬ CardLeM (size i) X := fun h =>
    not_cardLeM_of_ord_lt (reg i hi).1.1 (large i hi)
      (cardLeM_trans h (roots_bound defRoot indices finiteRoot))
  have unc : omegaM M ∈ₘ size i :=
    (reg i hi).1.1.1.1 _ (large i hi) _ (succCardM_spec omegaM_isCardinal).2.2.1
  obtain ⟨J,hJ,sz,avoids⟩ := LargeDelta.avoid (reg i hi) unc (card i hi)
    defBranch (delta i hi) few
  have contained : J ⊆ₘ clean i :=
    fun x hx => (spec i x).mpr ⟨hJ x hx,avoids x hx⟩
  exact ⟨sub,cardLeM_antisymm
    (cardLeM_trans (cardLeM_of_subM sub) (cardLeM_of_cardEqM (card i hi)))
    (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm sz)) (cardLeM_of_subM contained)),
    fun x hx => ((spec i x).mp hx).2⟩

theorem clean_petals {I : M} {clean root branch : M → M} (defRoot : DefFn1 M root)
    (avoid : ∀ i, i ∈ₘ I → ∀ x, x ∈ₘ clean i →
      (branch x ∩ₘ sUnionM (imageM I defRoot)) ⊆ₘ root i) :
    ∀ i j, i ∈ₘ I → j ∈ₘ I → ∀ x, x ∈ₘ clean i →
      ∀ a, a ∈ₘ (branch x \ₘ root i) → ¬ a ∈ₘ root j := by
  intro i j hi hj x hx a ha har
  obtain ⟨hb,hn⟩ := mem_sdiffM.mp ha
  exact hn (avoid i hi x hx a (mem_interM.mpr ⟨hb,mem_sUnionM.mpr
    ⟨root j,(mem_imageM defRoot).mpr ⟨j,hj,rfl⟩,har⟩⟩))

theorem two_meet {R U V X Y : M} (delta : U ∩ₘ V = R) (sub : U ⊆ₘ X) (sub' : V ⊆ₘ Y)
    (avoid : ∀ a, a ∈ₘ (X \ₘ U) → ¬ a ∈ₘ V)
    (avoid' : ∀ a, a ∈ₘ (Y \ₘ V) → ¬ a ∈ₘ U)
    (leaf : ∀ a, a ∈ₘ (X \ₘ U) → ¬ a ∈ₘ (Y \ₘ V)) : X ∩ₘ Y = R := by
  rw [← delta]
  apply extM
  intro a
  rw [mem_interM,mem_interM]
  constructor
  · rintro ⟨hx,hy⟩
    by_cases hu : a ∈ₘ U
    · exact ⟨hu,Classical.byContradiction (fun hv => avoid' a (mem_sdiffM.mpr ⟨hy,hv⟩) hu)⟩
    · have ha := mem_sdiffM.mpr ⟨hx,hu⟩
      exact (leaf a ha (mem_sdiffM.mpr ⟨hy,avoid a ha⟩)).elim
  · exact fun h => ⟨sub a h.1,sub' a h.2⟩

#print axioms two_meet
#print axioms clean_groups
#print axioms clean_petals
end E949.Double
