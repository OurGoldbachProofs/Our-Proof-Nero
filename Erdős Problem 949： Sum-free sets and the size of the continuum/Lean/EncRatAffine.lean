import EncAffine

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Enc
open E949.Iso E949.Syntax949

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    {n m : ℕ} (A : Presentation M (Space n)) (B : Presentation M (Space m))

/-- An affine map is determined by the images of zero and the standard basis. -/
theorem affine_test :
    ∃ D : M, IsFiniteM D ∧ D ⊆ₘ A.U ∧
      ∀ f g : M, MidMapM A.U B.U A.add B.add f → MidMapM A.U B.U A.add B.add g →
        restrictM f D = restrictM g D → f = g := by
  let basis := Pi.basisFun ℚ (Fin n)
  have small : (insert (A.e 0) (Set.range (fun i => A.e (basis i)))).Finite :=
    (Set.finite_range _).insert _
  obtain ⟨D,hD,eq⟩ := finite_realize small
  have sub : D ⊆ₘ A.U := by
    intro x hx
    change x ∈ members D at hx
    rw [eq] at hx
    rcases hx with rfl|⟨i,rfl⟩ <;> exact A.mem _
  refine ⟨D,hD,sub,?_⟩
  intro f g hf hg same
  obtain ⟨a,ha⟩ := decode_affine A B hf
  obtain ⟨b,hb⟩ := decode_affine A B hg
  have test : ∀ x, A.e x ∈ₘ D → affine a x = affine b x := by
    intro x hx
    apply B.inj
    rw [← ha,← hb,← appM_restrict hf.1 sub hx,← appM_restrict hg.1 sub hx,same]
  have c : a.2 = b.2 := by
    have z : A.e 0 ∈ members D := by rw [eq]; exact Or.inl rfl
    simpa [affine] using test 0 z
  have l : a.1 = b.1 := by
    apply basis.ext
    intro i
    have hi : A.e (basis i) ∈ members D := by rw [eq]; exact Or.inr ⟨i,rfl⟩
    simpa [affine,c] using test (basis i) hi
  have hab : a = b := Prod.ext l c
  apply func_extM hf.1 hg.1
  intro u hu
  obtain ⟨x,rfl⟩ := (A.rep _).mp hu
  rw [ha,hb,hab]

/-- Internal countability, including zero-dimensional domain or target. -/
theorem affine_card (wf : WellFounded (L_ZFC.Mem (M := M)))
    (small : CardLeM B.U (omegaM M)) {T : M}
    (valid : ∀ f : M, f ∈ₘ T → MidMapM A.U B.U A.add B.add f) :
    CardLeM T (omegaM M) := by
  obtain ⟨D,hd,sub,determined⟩ := affine_test A B
  have wi : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal,subM_refl _⟩
  have dsmall : CardLeM D (omegaM M) := by
    obtain ⟨k,hk,eq⟩ := hd
    exact cardLeM_trans (cardLeM_of_cardEqM eq)
      (cardLeM_of_subM (omegaM_isOrdinal.1 k hk))
  have bound := cardLeM_finSubM wi (cardLeM_prod wi dsmall small)
  have defRes : DefFn1 M (fun f => restrictM f D) := DefFn2.fix_right defFn2_restrictM D
  have maps : ∀ f : M, f ∈ₘ T → restrictM f D ∈ₘ finSubM (D ×ₘ B.U) := by
    intro f h
    have hf := isFuncM_restrict (valid f h).1 sub
    refine mem_finSubM.mpr ⟨hf.1, (finite_absolute wf _).mpr ?_⟩
    apply (((finite_absolute wf D).mp hd).image
      (fun x => opairM x (restrictM f D ⬝ₘ x))).subset
    intro z hz
    obtain ⟨x,hx,y,_,rfl⟩ := mem_prodM.mp (hf.1 z hz)
    exact ⟨x,hx,congrArg (opairM x) (appM_eq_of_mem hf hz)⟩
  apply cardLeM_trans _ bound
  refine ⟨mkFuncM T defRes,isFuncM_mkFuncM defRes maps,?_⟩
  intro f hf g hg e
  rw [appM_mkFuncM defRes maps hf,appM_mkFuncM defRes maps hg] at e
  exact determined f g (valid _ hf) (valid _ hg) e

#print axioms affine_card
end E949.Enc
