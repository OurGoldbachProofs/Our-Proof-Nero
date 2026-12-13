import CHStage
import Erdos1127.Forcing.Cardinals
open Erdos1127.Forcing
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.PrepTower
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
noncomputable section
def θ (g : M) := succCardM (cardM (omegaM M ∪ₘ sUnionM (ranM g)))
def μ (g : M) := succCardM (cardM (powersetM (θ g)))

theorem defCard : DefFn1 M (cardM (M := M)) := by
  apply Def2.iff_of_equiv (R := fun x y => IsCardinalM y ∧ CardEqM y x)
  · intro x y
    constructor
    · rintro ⟨hy,h⟩
      exact (cardM_eq_iff.mpr (cardEqM_symm h)).trans (cardM_eq_self hy)
    · rintro rfl
      exact ⟨cardM_isCardinal _,cardM_cardEq _⟩
  · exact (Def2.of_def1_right def1_isCardinalM).and def2_cardEqM.swap

theorem defTheta : DefFn1 M (θ (M := M)) :=
  (((defFn1_ranM.comp defFn1_sUnionM).comp
    (DefFn2.fix_left defFn2_unionM (omegaM M))).comp defCard).comp defFn1_succCardM

theorem defMu : DefFn1 M (μ (M := M)) :=
  ((defTheta.comp defFn1_powersetM).comp defCard).comp defFn1_succCardM

theorem below {x y : M} (hx : IsCardinalM x) (sub : x ⊆ₘ y) : x ∈ₘ succCardM (cardM y) := by
  have h := succCardM_spec (cardM_isCardinal y)
  have le := (cardLeM_iff_subM hx (cardM_isCardinal y)).mp
    (cardLeM_trans (cardLeM_of_subM sub) (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq y))))
  rcases ord_trichotomy hx.1 (cardM_isCardinal y).1 with lt|eq|gt
  · exact h.1.1.1 _ h.2.2.1 _ lt
  · exact eq.symm ▸ h.2.2.1
  · exact (mem_irreflM _ (le _ gt)).elim

theorem thetaCard (g : M) : IsCardinalM (θ g) :=
  (succCardM_spec (cardM_isCardinal _)).1

theorem muCard (g : M) : IsCardinalM (μ g) :=
  (succCardM_spec (cardM_isCardinal _)).1

theorem omega_lt_theta (g : M) : omegaM M ∈ₘ θ g :=
  below omegaM_isCardinal (fun _ h => mem_unionM.mpr (Or.inl h))

theorem theta_lt_mu (g : M) : θ g ∈ₘ μ g :=
  below (thetaCard g) (fun _ h => mem_powersetM.mpr ((thetaCard g).1.1 _ h))

structure Tower (F : M) : Prop where
  func : IsFuncM F (succCardM (omegaM M)) (ranM F)
  step : ∀ i, i ∈ₘ succCardM (omegaM M) → F ⬝ₘ i = μ (restrictM F i)

theorem exists_tower (M : Type*) [L_ZFC.Structure M] [M ⊨ ZFC] : ∃ F : M, Tower F := by
  obtain ⟨F,_,hf,hstep⟩ := transfinite_rec defMu (succCardM (omegaM M))
    (succCardM_spec omegaM_isCardinal).1.1
  exact ⟨F,hf,hstep⟩

variable {F i j : M}
theorem Tower.increasing (t : Tower F) (hi : i ∈ₘ succCardM (omegaM M)) (hj : j ∈ₘ i) :
    F ⬝ₘ j ∈ₘ θ (restrictM F i) := by
  have sub := (succCardM_spec omegaM_isCardinal).1.1.1 i hi
  apply below
  · rw [t.step _ (sub _ hj)]
    exact muCard _
  · intro z hz
    exact mem_unionM.mpr (Or.inr (mem_sUnionM.mpr ⟨_,mem_ranM.mpr ⟨j,
      mem_restrictM.mpr ⟨opairM_appM_mem t.func (sub _ hj),j,hj,_,rfl⟩⟩,hz⟩))


def κ (F : M) := sUnionM (ranM F)

theorem Tower.at_card (t : Tower F) (hi : i ∈ₘ succCardM (omegaM M)) :
    IsCardinalM (F ⬝ₘ i) := by rw [t.step _ hi]; exact muCard _

theorem Tower.union_iff (t : Tower F) {a : M} :
    a ∈ₘ κ F ↔ ∃ i, i ∈ₘ succCardM (omegaM M) ∧ a ∈ₘ (F ⬝ₘ i) := by
  rw [κ, mem_sUnionM]
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨i,hi,rfl⟩ := (CHStage.range_iff t.func).mp hu
    exact ⟨i,hi,h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨_,(CHStage.range_iff t.func).mpr ⟨i,hi,rfl⟩,h⟩

theorem Tower.card (t : Tower F) : IsCardinalM (κ F) := by
  constructor
  · apply isOrdinalM_sUnion
    intro u hu
    obtain ⟨i,hi,rfl⟩ := (CHStage.range_iff t.func).mp hu
    exact (t.at_card hi).1
  · intro a ha he
    obtain ⟨i,hi,lt⟩ := t.union_iff.mp ha
    exact not_cardLeM_of_ord_lt (t.at_card hi) lt
      (cardLeM_trans (cardLeM_of_subM (fun x hx => t.union_iff.mpr ⟨i,hi,hx⟩))
        (cardLeM_of_cardEqM (cardEqM_symm he)))

theorem infCard_of_omega {a : M} (h : omegaM M ⊆ₘ a) : IsInfCardinalM (cardM a) :=
  ⟨cardM_isCardinal _, (cardLeM_iff_subM omegaM_isCardinal (cardM_isCardinal _)).mp
   (cardLeM_trans (cardLeM_of_subM h) (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq a))))⟩

theorem theta_reg (g : M) : IsRegularCardM (θ g) :=
  succCardM_isRegular (infCard_of_omega (fun _ h => mem_unionM.mpr (Or.inl h)))

theorem mu_reg (g : M) : IsRegularCardM (μ g) :=
  succCardM_isRegular (infCard_of_omega (fun a ha => mem_powersetM.mpr
    ((thetaCard g).1.1 _ ((thetaCard g).1.1 _ (omega_lt_theta g) a ha))))

theorem Tower.next (t : Tower F) (hi : i ∈ₘ succCardM (omegaM M)) :
    F ⬝ₘ i ∈ₘ κ F := by
  have hω : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal, subM_refl _⟩
  have defc : DefFn1 M (fun _ => i) := DefFn1.const i
  obtain ⟨j,hj,hij⟩ := CHStage.bounded hω (S := imageM (omegaM M) defc)
    (by intro x hx; obtain ⟨_,_,rfl⟩ := (mem_imageM defc).mp hx; exact hi)
    (CHStage.image_bound defc (cardLeM_of_subM (subM_refl _)))
  refine t.union_iff.mpr ⟨j,hj,?_⟩
  rw [t.step _ hj]
  exact (muCard _).1.1 _ (theta_lt_mu _) _ (t.increasing hj (hij _
    ((mem_imageM defc).mpr ⟨emptyM M,mem_omegaM_zero,rfl⟩)))


theorem Tower.strong_limit (t : Tower F) {a : M} (ha : a ∈ₘ κ F) :
    cardM (powersetM a) ∈ₘ κ F := by
  obtain ⟨i,hi,hai⟩ := t.union_iff.mp ha
  obtain ⟨j,hj,hij⟩ := t.union_iff.mp (t.next hi)
  obtain ⟨k,hk,hjk⟩ := t.union_iff.mp (t.next hj)
  have ord : IsOrdinalM (succCardM (omegaM M)) := (succCardM_spec omegaM_isCardinal).1.1
  have jk : j ∈ₘ k := by
    rcases ord_trichotomy (isOrdinalM_mem ord hj) (isOrdinalM_mem ord hk) with lt|eq|gt
    · exact lt
    · subst k; exact (mem_irreflM _ hjk).elim
    · have rev := t.increasing hj gt
      have lt := (muCard (restrictM F j)).1.1 _ (theta_lt_mu _) _ rev
      rw [← t.step _ hj] at lt
      exact (mem_irreflM _ ((t.at_card hk).1.1 _ hjk _ lt)).elim
  have sub : powersetM a ⊆ₘ powersetM (θ (restrictM F k)) := by
    have h := t.increasing hk jk
    intro z hz
    exact mem_powersetM.mpr (subM_trans (mem_powersetM.mp hz)
      (subM_trans ((t.at_card hi).1.1 _ hai)
        (subM_trans ((t.at_card hj).1.1 _ hij) ((thetaCard _).1.1 _ h))))
  have bound := cardM_le_iff.mpr (cardLeM_of_subM sub)
  refine t.union_iff.mpr ⟨k,hk,?_⟩
  rw [t.step _ hk]
  have h := succCardM_spec (cardM_isCardinal (powersetM (θ (restrictM F k))))
  rcases ord_trichotomy (cardM_isCardinal (powersetM a)).1 h.2.1.1 with lt|eq|gt
  · exact h.1.1.1 _ h.2.2.1 _ lt
  · rw [eq]; exact h.2.2.1
  · exact (mem_irreflM _ (bound _ gt)).elim

theorem Tower.countable_bounded (t : Tower F) {B : M} (sub : B ⊆ₘ κ F)
    (small : CardLeM B (omegaM M)) :
    ∃ i, i ∈ₘ succCardM (omegaM M) ∧ B ⊆ₘ (F ⬝ₘ i) := by
  obtain ⟨i,hi,hs⟩ := CHStage.bounded_stage ⟨omegaM_isCardinal,subM_refl _⟩ t.func sub small
  refine ⟨i,hi,?_⟩
  rw [t.step _ hi]
  exact subM_trans hs (by
    intro z hz
    · obtain ⟨u,hu,hz⟩ := mem_sUnionM.mp hz
      have sub := (succCardM_spec omegaM_isCardinal).1.1.1 _ hi
      obtain ⟨j,hj,rfl⟩ := (CHStage.range_iff (isFuncM_restrict t.func sub)).mp hu
      rw [appM_restrict t.func sub hj] at hz
      exact (muCard _).1.1 _ (theta_lt_mu _) _
        ((thetaCard _).1.1 _ (t.increasing hi hj) _ hz))

#print axioms Tower.strong_limit
#print axioms Tower.countable_bounded
#print axioms Tower.card
#print axioms Tower.next
#print axioms mu_reg

#print axioms exists_tower
#print axioms Tower.increasing
end
end E949.PrepTower
