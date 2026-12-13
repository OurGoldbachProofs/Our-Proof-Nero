import PrepShapeLater
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.Enc
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {κ F b q j : M}

theorem insideE_mem {i d : M} (vq : Valid κ q) (active : topCode b ∈ₘ sideCode q)
    (hi : i ∈ₘ fstM (topCode b)) (hj : j ∈ₘ fstM (topCode b))
    (he : edge (edgeCode q) i j d) : edge (insideE b q) i j d := by
  obtain ⟨vi,vj,_⟩ := (vq.2.2.2.2.1 i j).mp (mem_domM.mpr ⟨d,he⟩)
  have k := vq.2.2.2.2.2 _ he
  simp only [fstM_opairM,sndM_opairM] at k
  exact mem_interM.mpr ⟨he,opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr
    ⟨mem_interM.mpr ⟨vi,hi⟩,mem_interM.mpr ⟨vj,hj⟩⟩,k.2.2 _ active hi hj⟩⟩

theorem edge_finite (wf : WellFounded (L_ZFC.Mem (M := M))) (vq : Valid κ q) :
    IsFiniteM (edgeCode q) := by
  have fin := (finite_absolute wf _).mp vq.2.1.2.2.2.2.2.2.1
  apply (finite_absolute wf _).mpr
  apply ((fin.prod fin).image (fun p => opairM (opairM p.1 p.2)
    (edgeCode q ⬝ₘ (opairM p.1 p.2)))).subset
  intro a ha
  obtain ⟨i,j,c,hi,hj,_,rfl⟩ := vq.edge_mem ha
  refine ⟨(i,j),⟨hi,hj⟩,?_⟩
  exact congrArg (opairM _) (appM_eq_of_mem vq.2.2.2.1 ha)

theorem trace_later (wf : WellFounded (L_ZFC.Mem (M := M))) (s : LimitSpec κ F b)
    (vq : Valid κ q)
    (mono : ∀ i, i ∈ₘ omegaM M → ∀ n, n ∈ₘ omegaM M → i ⊆ₘ n →
      family (F ⬝ₘ i) ⊆ₘ family (F ⬝ₘ n) ∧ topSet (F ⬝ₘ i) ⊆ₘ topSet (F ⬝ₘ n) ∧
      height (F ⬝ₘ i) ⊆ₘ height (F ⬝ₘ n)) :
    Later (fun n => insideV b q ∈ₘ finSubM (topSet (F ⬝ₘ n)) ∧
      insideE b q ∈ₘ finSubM (((topSet (F ⬝ₘ n)) ×ₘ (topSet (F ⬝ₘ n))) ×ₘ height (F ⬝ₘ n))) := by
  have fv : IsFiniteM (insideV b q) :=
    isFiniteM_of_subM (fun _ h => (mem_interM.mp h).1) vq.2.1.2.2.2.2.2.2.1
  have fe : IsFiniteM (insideE b q) :=
    isFiniteM_of_subM (fun _ h => (mem_interM.mp h).1) (edge_finite wf vq)
  have lv : Later (fun n => ∀ x ∈ members (insideV b q), x ∈ₘ topSet (F ⬝ₘ n)) := by
    apply Later.finite ((finite_absolute wf _).mp fv)
    intro x hx
    obtain ⟨i,hi,h⟩ := (s.coordinates x).mp (mem_interM.mp hx).2
    exact ⟨i,hi,fun n hn sub => (mono i hi n hn sub).2.1 _ h⟩
  have le : Later (fun n => ∀ x ∈ members (insideE b q), sndM x ∈ₘ height (F ⬝ₘ n)) := by
    apply Later.finite ((finite_absolute wf _).mp fe)
    intro x hx
    obtain ⟨u,_,r,hr,rfl⟩ := mem_prodM.mp (mem_interM.mp hx).2
    obtain ⟨i,hi,h⟩ := (s.ranks r).mp hr
    exact ⟨i,hi,fun n hn sub => by rw [sndM_opairM]; exact (mono i hi n hn sub).2.2 _ h⟩
  apply (lv.both le).map
  rintro n ⟨hv,he⟩
  refine ⟨mem_finSubM.mpr ⟨hv,fv⟩,mem_finSubM.mpr ⟨?_,fe⟩⟩
  intro x hx
  have d := he x hx
  obtain ⟨u,hu,r,_,rfl⟩ := mem_prodM.mp (mem_interM.mp hx).2
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_prodM.mp hu
  rw [sndM_opairM] at d
  exact opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hv i hi,hv j hj⟩,d⟩
#print axioms trace_later
end E949.Prep.Code
