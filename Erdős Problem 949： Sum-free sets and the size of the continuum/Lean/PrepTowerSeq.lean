import PrepTowerPower
import PrepLayerSlice
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.PrepTower
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
noncomputable section
abbrev index (M : Type*) [L_ZFC.Structure M] [M ⊨ ZFC] := succCardM (omegaM M)
theorem indexOrd : IsOrdinalM (index M) := (succCardM_spec omegaM_isCardinal).1.1
theorem later {i : M} (hi : i ∈ₘ index M) : ∃ j, j ∈ₘ index M ∧ i ∈ₘ j := by
  have defc : DefFn1 M (fun _ => i) := DefFn1.const i
  obtain ⟨j,hj,hij⟩ := CHStage.bounded ⟨omegaM_isCardinal,subM_refl _⟩ (S := imageM (omegaM M) defc)
    (by intro x hx; obtain ⟨_,_,rfl⟩ := (mem_imageM defc).mp hx; exact hi)
    (CHStage.image_bound defc (cardLeM_of_subM (subM_refl _)))
  exact ⟨j,hj,hij _ ((mem_imageM defc).mpr ⟨emptyM M,mem_omegaM_zero,rfl⟩)⟩
variable {F i j : M}
def θseq (F : M) := mkFuncM (index M) ((DefFn2.fix_left defFn2_restrictM F).comp defTheta)
theorem seq_app (F : M) (hi : i ∈ₘ index M) :
    θseq F ⬝ₘ i = θ (restrictM F i) := by
  let d := (DefFn2.fix_left defFn2_restrictM F).comp defTheta
  exact appM_mkFuncM d (Y := imageM (index M) d)
    (fun a ha => (mem_imageM d).mpr ⟨a,ha,rfl⟩) hi

theorem seq_regular (F : M) : Layer.regularOn (θseq F) (index M) := by
  intro i hi
  rw [seq_app F hi]
  exact theta_reg _

theorem Tower.seq_lt (t : Tower F) (hi : i ∈ₘ index M) : θseq F ⬝ₘ i ∈ₘ (F ⬝ₘ i) := by
  rw [seq_app F hi,t.step i hi]
  exact theta_lt_mu _

theorem Tower.seq_func (t : Tower F) : IsFuncM (θseq F) (index M) (κ F) := by
  apply isFuncM_mkFuncM
  intro a ha
  exact t.union_iff.mpr ⟨a,ha,by rw [t.step a ha]; exact theta_lt_mu _⟩

theorem Tower.tail (t : Tower F) (hj : j ∈ₘ index M) (hij : i ∈ₘ j) :
    F ⬝ₘ i ∈ₘ (θseq F ⬝ₘ j) := by rw [seq_app F hj]; exact t.increasing hj hij

theorem Tower.prefix (t : Tower F) (hi : i ∈ₘ index M) (hj : j ∈ₘ succOrdM i) :
    (θseq F ⬝ₘ j) ⊆ₘ (θseq F ⬝ₘ i) := by
  rcases mem_succOrdM.mp hj with rfl|h
  · exact subM_refl _
  rw [seq_app _ hi]
  have jmem := indexOrd.1 _ hi _ h
  exact subM_trans ((t.at_card jmem).1.1 _ (t.seq_lt jmem))
    ((thetaCard _).1.1 _ (t.increasing hi h))

theorem Tower.height (t : Tower F) :
    ∃ h : M, IsFuncM h (κ F) (index M) ∧
      ∀ x, x ∈ₘ κ F → (∃ a, a ∈ₘ (h ⬝ₘ x)) ∧
        ∀ i, i ∈ₘ index M → (h ⬝ₘ x) ⊆ₘ i → x ∈ₘ (θseq F ⬝ₘ i) := by
  have rel : Def2 M (fun x j => ∃ a, a ∈ₘ j ∧ x ∈ₘ (F ⬝ₘ a)) :=
    Def2.ex_of_def3 ((Def3.of_def2_12 Def2.mem.swap).and
      (Def3.of_def2_02 (CH.family_mem_def (DefFn2.fix_left defFn2_appM F)).swap))
  obtain ⟨f,d,spec⟩ := CH.select_internal (κ F) (index M) rel (by
    intro x hx
    obtain ⟨i,hi,h⟩ := t.union_iff.mp hx
    obtain ⟨j,hj,hij⟩ := later hi
    exact ⟨j,hj,i,hij,h⟩)
  have closed := fun x hx => (spec x hx).1
  refine ⟨_,isFuncM_mkFuncM d closed,?_⟩
  intro x hx
  rw [appM_mkFuncM d closed hx]
  obtain ⟨_,a,ha,h⟩ := spec x hx
  refine ⟨⟨a,ha⟩,?_⟩
  intro i hi le
  rw [seq_app _ hi]
  exact (thetaCard _).1.1 _ (t.increasing hi (le _ ha)) _ h

#print axioms Tower.height
#print axioms Tower.seq_func
#print axioms Tower.prefix
#print axioms Tower.tail
end
end E949.PrepTower
