import EncRatAffine

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Enc
open E949.Iso E949.Syntax949

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    {n m : ℕ} (A : Presentation M (Space n)) (B : Presentation M (Space m))

theorem space_card (wf : WellFounded (L_ZFC.Mem (M := M))) :
    CardLeM A.U (omegaM M) := by
  obtain ⟨Q,dQ,spec,small⟩ :=
    scale_relation A.U A.e A.inj A.rep A.add A.definable A.law (by
      intro k hk
      obtain ⟨l,hl⟩ := standard_nat wf k hk
      exact ⟨l,hl.symm⟩)
  have oracle : Lines A Q := ⟨dQ,spec,small⟩
  have wi : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal,subM_refl _⟩
  have cover : ∀ s : Finset (Fin n), ∃ H : M, H ⊆ₘ A.U ∧ CardLeM H (omegaM M) ∧
      ∀ x : Space n, (∀ i, i ∉ s → x i = 0) → A.e x ∈ₘ H := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨T,ht,coeff⟩ := oracle.small 0
      have hz : A.e 0 ∈ₘ T := by simpa using coeff 0
      refine ⟨singM (A.e 0),fun u hu => ?_,cardLeM_trans (cardLeM_of_subM ?_) ht,?_⟩
      · rw [mem_singM.mp hu]
        exact A.mem 0
      · intro u hu
        rw [mem_singM.mp hu]
        exact hz
      · intro x hx
        have h : x = 0 := funext fun i => hx i (by simp)
        rw [h]
        exact mem_singM.mpr rfl
    | @insert i s hi ih =>
      obtain ⟨H,sub,bound,all⟩ := ih
      let v : Space n := fun j => if j = i then 1 else 0
      obtain ⟨K,hk,cost⟩ := image_line A oracle H sub v
      refine ⟨K,?_,cost _ wi bound,?_⟩
      · intro z hz
        obtain ⟨_,_,_,rfl⟩ := (hk _).mp hz
        exact A.mem _
      · intro x hx
        let y := x - x i • v
        have hy : ∀ j, j ∉ s → y j = 0 := by
          intro j hj
          by_cases h : j = i
          · subst j
            simp [y,v]
          · simp [y,v,h,hx j (by simp [h,hj])]
        exact (hk _).mpr ⟨y,all y hy,x i,by rw [show y + x i • v = x from sub_add_cancel _ _]⟩
  obtain ⟨H,_,bound,all⟩ := cover Finset.univ
  apply cardLeM_trans _ bound
  apply cardLeM_of_subM
  intro z hz
  obtain ⟨x,rfl⟩ := (A.rep z).mp hz
  exact all x (fun i hi => (hi (Finset.mem_univ _)).elim)

theorem affine_countable (wf : WellFounded (L_ZFC.Mem (M := M))) {T : M}
    (valid : ∀ f : M, f ∈ₘ T → MidMapM A.U B.U A.add B.add f) :
    CardLeM T (omegaM M) := affine_card A B wf (space_card B wf) valid

#print axioms affine_countable
end E949.Enc
