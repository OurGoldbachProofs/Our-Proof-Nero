import CHStage
import PrepHit
import LargeDeltaCard
import CHClosureFamily
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
local notation "ω₁" => succCardM (omegaM M)

theorem single_blocks (J : M) : Blocks J singM := by
  constructor
  · intro j _
    have eq : singM j = insertM j (emptyM M) := extM fun z => by simp
    rw [eq]
    exact isFiniteM_insert isFiniteM_empty
  · intro i j _ _ ne x hx hy
    exact ne ((mem_singM.mp hx).symm.trans (mem_singM.mp hy))

theorem large_rest {lam E X : M} (reg : IsRegularCardM lam)
    (unc : omegaM M ∈ₘ lam) (big : CardLeM lam E) (small : ¬ CardLeM lam X) :
    ∃ J, J ⊆ₘ E ∧ CardLeM lam J ∧ ∀ x, x ∈ₘ J → ¬ x ∈ₘ X := by
  let d := (Def1.mem_const X).not
  let J := sepM E d
  refine ⟨J,sepM_sub d,?_,fun _ h => ((mem_sepM d).mp h).2⟩
  have size : ¬ CardLeM lam (pairM X J) := by
    have fin : IsFiniteM (pairM X J) := by
      have eq : pairM X J = insertM X (insertM J (emptyM M)) := extM fun x => by simp
      rw [eq]
      exact isFiniteM_insert (isFiniteM_insert isFiniteM_empty)
    exact (LargeDelta.small_iff reg.1.1 _).mpr
      (reg.1.1.1.1 _ unc _ (isFiniteM_iff_cardM_mem_omegaM.mp fin))
  obtain ⟨a,ha,h⟩ := LargeDelta.large_class reg unc big size
    (show DefFn1 M (fun x => x) from Def2.eq) (by
      intro x hx
      by_cases h : x ∈ₘ X
      · exact ⟨X,mem_pairM.mpr (.inl rfl),h⟩
      · exact ⟨J,mem_pairM.mpr (.inr rfl),(mem_sepM d).mpr ⟨hx,h⟩⟩)
  rcases mem_pairM.mp ha with rfl|rfl
  · exact (small h).elim
  · exact h

theorem late_of_hit {K : M} {f : M → M → M} (hit : Hit K ω₁ ω₁ f)
    (df : DefFn2 M f) : Late K (fun x y c => f y x = c) := by
  intro lam E I B d reg huge sub eq size db dd bs ds blocks
  have ho := succCardM_spec (omegaM_isCardinal (M := M))
  have unc := reg.1.1.1.1 _ huge _ ho.2.2.1
  have rel : Def3 M (fun i x y => f y x = d i) := by
    have h4 : Definable M (fun a : Fin 4 → M => d (a 0) = a 3 ∧ f (a 2) (a 1) = a 3) :=
      (Definable.iff_of_equiv (fun a => by simp)
        (Definable.reindex (g := (![0,3] : Fin 2 → Fin 4)) dd)).and
      (Definable.iff_of_equiv (fun a => by simp)
        (Definable.reindex (g := (![2,1,3] : Fin 3 → Fin 4)) df))
    exact (Definable.ex h4).iff_of_equiv fun a => by simp [Fin.snoc]; rfl
  have ok : Def2 M (fun i x => ∀ y, y ∈ₘ B i → x ≠ y ∧ f y x = d i) :=
    Def2.all_of_def3 ((Def3.of_def2_02 (CH.family_mem_def db)).imp
      ((Def3.of_def2_12 Def2.eq.not).and rel))
  let Y := fun i => sepM E (Def1.of_def2_left i ok)
  have dy : DefFn1 M Y := CH.fiber_def E ok
  have badD := (Def1.comp_fn dy (Def1.of_def2_left lam def2_cardLeM)).not
  let bad := sepM I badD
  refine ⟨bad,?_,?_⟩
  · by_cases le : CardLeM ω₁ bad
    · have small : ¬ CardLeM lam (sUnionM (imageM bad dy)) := by
        apply LargeDelta.small_union reg unc
        · exact fun h => not_cardLeM_of_ord_lt reg.1.1 huge
            (cardLeM_trans h (CHStage.image_bound dy (cardLeM_trans
              (cardLeM_of_subM (sepM_sub badD)) (cardLeM_of_cardEqM size))))
        · intro a ha
          obtain ⟨i,hi,rfl⟩ := (mem_imageM dy).mp ha
          exact ((mem_sepM badD).mp hi).2
      obtain ⟨J,hj,big,out⟩ := large_rest reg unc (cardLeM_of_cardEqM (cardEqM_symm eq)) small
      have lt : CardLtM ω₁ J :=
        ⟨cardLeM_trans (cardLeM_of_subM (reg.1.1.1.1 _ huge)) big,fun e =>
          not_cardLeM_of_ord_lt reg.1.1 huge (cardLeM_trans big (cardLeM_of_cardEqM (cardEqM_symm e)))⟩
      have bi : bad ⊆ₘ I := sepM_sub badD
      obtain ⟨i,j,hi,hjj,h⟩ := hit bad J B singM d le lt db defFn1_singM dd
        (fun i hi => bs i (bi i hi))
        (fun j hjj x hx => (mem_singM.mp hx).symm ▸ sub j (hj j hjj))
        (fun i hi => ds i (bi i hi))
        ⟨fun i hi => blocks.1 _ (bi i hi),fun a b ha hb => blocks.2 a b (bi _ ha) (bi _ hb)⟩
        (single_blocks J)
      exfalso
      apply (out j hjj)
      refine mem_sUnionM.mpr ⟨Y i,(mem_imageM dy).mpr ⟨i,hi,rfl⟩,
        (mem_sepM _).mpr ⟨hj j hjj,?_⟩⟩
      intro y hy
      have he := h y hy j (mem_singM.mpr rfl)
      exact ⟨Ne.symm he.1,he.2⟩
    · have hm := (LargeDelta.small_iff ho.1 bad).mp le
      exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq bad)))
        (cardLeM_of_subM (ho.2.2.2 _ hm (cardM_isCardinal _)))
  · intro i hi hv
    have large : CardLeM lam (Y i) := by
      by_contra no
      exact hv ((mem_sepM badD).mpr ⟨hi,no⟩)
    have sy : Y i ⊆ₘ E := sepM_sub _
    refine ⟨Y i,sy,cardLeM_antisymm
      (cardLeM_trans (cardLeM_of_subM sy) (cardLeM_of_cardEqM eq)) large,?_⟩
    intro x hx
    have hx' := ((mem_sepM (Def1.of_def2_left i ok)).mp hx).2
    exact ⟨fun h => (hx' x h).1 rfl,fun y hy => ⟨d i,(hx' y hy).2,subM_refl _⟩⟩

theorem late_of_dominating_hit {K : M} {f : M → M → M}
    {colour : M → M → M → Prop} (hit : Hit K ω₁ ω₁ f) (df : DefFn2 M f)
    (dom : ∀ x, x ∈ₘ K → ∀ y, y ∈ₘ K → x ≠ y →
      ∃ c, colour x y c ∧ f y x ⊆ₘ c) : Late K colour := by
  intro lam E I B d reg huge sub eq size db dd bs ds blocks
  obtain ⟨bad,small,good⟩ := late_of_hit hit df lam E I B d reg huge sub eq size db dd bs ds blocks
  refine ⟨bad,small,?_⟩
  intro j hj hbad
  obtain ⟨Y,sy,ly,gy⟩ := good j hj hbad
  refine ⟨Y,sy,ly,?_⟩
  intro x hx
  obtain ⟨out,h⟩ := gy x hx
  refine ⟨out,?_⟩
  intro y hy
  obtain ⟨_,rfl,le⟩ := h y hy
  obtain ⟨c,hc,hc'⟩ := dom x (sub x (sy x hx)) y (bs j hj y hy)
    (fun e => out (e.symm ▸ hy))
  exact ⟨c,hc,subM_trans le hc'⟩

#print axioms late_of_dominating_hit
#print axioms late_of_hit
end E949.Prep
