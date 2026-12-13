import PrepTower
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.PrepTower
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem power_mono {X Y : M} (le : CardLeM X Y) :
    CardLeM (powersetM X) (powersetM Y) := by
  obtain ⟨f,hf,inj⟩ := le
  have d := DefFn2.fix_left defFn2_appM f
  have rel : Def2 M (fun A z => ∃ x, x ∈ₘ A ∧ (f ⬝ₘ x) = z) :=
    Def2.ex_of_def3 ((Def3.of_def2_02 Def2.mem.swap).and (Def3.of_def2_12 d.swap))
  have dd : DefFn1 M (fun A => imageM A d) := by
    apply Def2.iff_of_equiv (R := fun A B => ∀ z, z ∈ₘ B ↔ ∃ x, x ∈ₘ A ∧ (f ⬝ₘ x) = z)
    · intro A B
      constructor
      · intro h; exact extM fun z => (mem_imageM d).trans (h z).symm
      · rintro rfl z; exact mem_imageM d
    · exact Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).iff (Def3.of_def2_02 rel))
  have inside : ∀ A, A ∈ₘ powersetM X → imageM A d ∈ₘ powersetM Y := by
    intro A ha
    apply mem_powersetM.mpr
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (mem_imageM d).mp hz
    exact appM_mem hf (mem_powersetM.mp ha x hx)
  refine ⟨mkFuncM _ dd,isFuncM_mkFuncM dd inside,?_⟩
  intro A ha B hb he
  rw [appM_mkFuncM dd inside ha,appM_mkFuncM dd inside hb] at he
  have iff : ∀ A, A ∈ₘ powersetM X → ∀ x, x ∈ₘ X → (x ∈ₘ A ↔ (f ⬝ₘ x) ∈ₘ imageM A d) := by
    intro C hc x hx
    constructor
    · exact fun h => (mem_imageM d).mpr ⟨x,h,rfl⟩
    · intro h
      obtain ⟨y,hy,eq⟩ := (mem_imageM d).mp h
      exact inj _ (mem_powersetM.mp hc _ hy) _ hx eq ▸ hy
  apply extM
  intro x
  by_cases hx : x ∈ₘ X
  · rw [iff A ha x hx,iff B hb x hx,he]
  · exact ⟨fun h => (hx (mem_powersetM.mp ha _ h)).elim,
      fun h => (hx (mem_powersetM.mp hb _ h)).elim⟩

variable {F : M}

theorem Tower.stage_inf (t : Tower F) {i : M} (hi : i ∈ₘ succCardM (omegaM M)) :
    IsInfCardinalM (F ⬝ₘ i) := by
  rw [t.step i hi]
  exact ⟨muCard _,subM_trans ((thetaCard _).1.1 _ (omega_lt_theta _))
    ((muCard _).1.1 _ (theta_lt_mu _))⟩

theorem Tower.index_lt (t : Tower F) : succCardM (omegaM M) ∈ₘ κ F := by
  have h := succCardM_spec (omegaM_isCardinal (M := M))
  have hi := h.2.2.1
  have hm := t.next hi
  rw [t.step _ hi] at hm
  have ht := omega_lt_theta (restrictM F (omegaM M))
  have hu := (t.card).1.1 _ hm _ (theta_lt_mu _)
  rcases ord_trichotomy h.1.1 (thetaCard _).1 with lt|eq|gt
  · exact t.card.1.1 _ hu _ lt
  · exact eq.symm ▸ hu
  · exact (mem_irreflM _ (h.2.2.2 _ gt (thetaCard _) _ ht)).elim

theorem Tower.exponent (t : Tower F) :
    CardLeM (funsM (omegaM M) (κ F)) (κ F) := by
  have ho := succCardM_spec (omegaM_isCardinal (M := M))
  have inf : IsInfCardinalM (κ F) := ⟨t.card,subM_trans (ho.1.1.1 _ ho.2.2.1)
    (t.card.1.1 _ t.index_lt)⟩
  have dd := DefFn2.fix_left defFn2_funsM (omegaM M)
  have le : funsM (omegaM M) (κ F) ⊆ₘ sUnionM (imageM (ranM F) dd) := by
    intro f hf
    have func := mem_funsM.mp hf
    have sub : ranM f ⊆ₘ κ F := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := (CHStage.range_iff func).mp hy
      exact appM_mem func hx
    obtain ⟨i,hi,small⟩ := t.countable_bounded sub
      (CHStage.range_bound func (cardLeM_of_subM (subM_refl _)))
    refine mem_sUnionM.mpr ⟨_,(mem_imageM dd).mpr ⟨_,appM_mem t.func hi,rfl⟩,
      mem_funsM.mpr ⟨?_,?_⟩⟩
    · intro p hp
      obtain ⟨a,ha,b,_,eq⟩ := mem_prodM.mp (func.1 p hp)
      subst p
      exact opairM_mem_prodM.mpr ⟨ha,small b (mem_ranM.mpr ⟨a,hp⟩)⟩
    · intro x hx
      obtain ⟨y,hy,hxy,uniq⟩ := func.2 x hx
      exact ⟨y,small y (mem_ranM.mpr ⟨x,hxy⟩),hxy,uniq⟩
  apply cardLeM_trans (cardLeM_of_subM le)
  apply cardLeM_sUnion inf (CHStage.image_bound dd
    (CHStage.range_bound t.func (cardLeM_of_subM (t.card.1.1 _ t.index_lt))))
  intro a ha
  obtain ⟨u,hu,rfl⟩ := (mem_imageM dd).mp ha
  obtain ⟨i,hi,rfl⟩ := (CHStage.range_iff t.func).mp hu
  have h := t.stage_inf hi
  apply cardLeM_trans (Y := powersetM (omegaM M ×ₘ (F ⬝ₘ i)))
    (cardLeM_of_subM (fun _ hf => mem_powersetM.mpr (mem_funsM.mp hf).1))
  apply cardLeM_trans (power_mono (cardLeM_prod h (cardLeM_of_subM h.2)
    (cardLeM_of_subM (subM_refl _))))
  exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _)))
    (cardLeM_of_subM (t.card.1.1 _ (t.strong_limit (t.next hi))))

theorem Tower.power_eq (t : Tower F) :
    CardEqM (funsM (omegaM M) (κ F)) (κ F) := by
  apply cardLeM_antisymm t.exponent
  have d := DefFn2.fix_right defFn2_appM (emptyM M)
  have ha : ∀ f, f ∈ₘ funsM (omegaM M) (κ F) → (f ⬝ₘ emptyM M) ∈ₘ κ F :=
    fun _ hf => appM_mem (mem_funsM.mp hf) mem_omegaM_zero
  apply cardLeM_of_surj (isFuncM_mkFuncM d ha)
  intro z hz
  have dc : DefFn1 M (fun _ => z) := DefFn1.const z
  have hc : ∀ _x, _x ∈ₘ omegaM M → z ∈ₘ κ F := fun _ _ => hz
  have hf := mem_funsM.mpr (isFuncM_mkFuncM dc hc)
  exact ⟨_,hf,(appM_mkFuncM d ha hf).trans (appM_mkFuncM dc hc mem_omegaM_zero)⟩
#print axioms Tower.power_eq
#print axioms Tower.exponent
end E949.PrepTower
