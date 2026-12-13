import IsoImage
import IsoScale
import Finite949
import HistorySyntax

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Enc
open E949.Iso E949.Syntax949

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    {n m : ℕ} (A : Presentation M (Space n)) (B : Presentation M (Space m))

def MidMapM (U V : M) (addA addB : M → M → M) (f : M) : Prop :=
  IsFuncM f U V ∧ ∀ x, x ∈ₘ U → ∀ y, y ∈ₘ U → ∀ z, z ∈ₘ U →
    addA x y = addA z z → addB (f ⬝ₘ x) (f ⬝ₘ y) = addB (f ⬝ₘ z) (f ⬝ₘ z)

private theorem graph_partial (wf : WellFounded (L_ZFC.Mem (M := M)))
    (a : Aff n m) (s : Finset (Fin n)) :
    ∃ H : M, ∀ z : M, z ∈ₘ H ↔ ∃ x : Space n,
      (∀ i, i ∉ s → x i = 0) ∧ (A.prod B).e (x, affine a x) = z := by
  let P := A.prod B
  obtain ⟨Q,dQ,spec,small⟩ :=
    scale_relation P.U P.e P.inj P.rep P.add P.definable P.law (by
      intro k hk
      obtain ⟨l,hl⟩ := standard_nat wf k hk
      exact ⟨l,hl.symm⟩)
  have oracle : Lines P Q := ⟨dQ,spec,small⟩
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨singM (P.e (0,affine a 0)),?_⟩
    intro z
    rw [mem_singM]
    constructor
    · rintro rfl
      exact ⟨0,fun _ _ => rfl,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      have : x = 0 := funext fun i => hx i (by simp)
      rw [this]
  | @insert i s hi ih =>
    obtain ⟨H,hh⟩ := ih
    have sub : H ⊆ₘ P.U := by
      intro u hu
      obtain ⟨x,_,rfl⟩ := (hh _).mp hu
      exact P.mem _
    let v : Space n := fun j => if j = i then 1 else 0
    have law (x : Space n) (r : ℚ) :
        (x, affine a x) + r • (v,a.1 v) = (x + r • v, affine a (x + r • v)) := by
      refine Prod.ext rfl ?_
      change affine a x + r • a.1 v = affine a (x + r • v)
      rw [affine,affine,map_add,map_smul]
      abel
    obtain ⟨K,hk,_⟩ := image_line P oracle H sub (v,a.1 v)
    refine ⟨K,fun z => ?_⟩
    rw [hk]
    constructor
    · rintro ⟨w,hw,r,rfl⟩
      obtain ⟨x,hx,he⟩ := (hh _).mp hw
      have e : (x,affine a x) = w := P.inj he
      subst w
      refine ⟨x+r • v,?_,by rw [law]⟩
      intro j hj
      simp only [Finset.mem_insert,not_or] at hj
      simp [v,hj.1,hx j hj.2]
    · rintro ⟨x,hx,rfl⟩
      let y := x - x i • v
      have hy : ∀ j, j ∉ s → y j = 0 := by
        intro j hj
        by_cases h : j = i
        · subst j
          simp [y,v]
        · simp [y,v,h,hx j (by simp [h,hj])]
      exact ⟨(y,affine a y),(hh _).mpr ⟨y,hy,rfl⟩,x i,by rw [law, show y + x i • v = x from sub_add_cancel _ _]⟩

theorem encode_affine (wf : WellFounded (L_ZFC.Mem (M := M)))
    (a : Aff n m) :
    ∃ f : M, MidMapM A.U B.U A.add B.add f ∧
      ∀ x, (f ⬝ₘ A.e x) = B.e (affine a x) := by
  obtain ⟨f,H⟩ := graph_partial A B wf a Finset.univ
  have graph (x : Space n) : opairM (A.e x) (B.e (affine a x)) ∈ₘ f :=
    (H _).mpr ⟨x,fun _ hi => (hi (Finset.mem_univ _)).elim,rfl⟩
  have hf : IsFuncM f A.U B.U := by
    constructor
    · intro z hz
      obtain ⟨x,_,rfl⟩ := (H _).mp hz
      exact (A.prod B).mem _
    · intro u hu
      obtain ⟨x,rfl⟩ := (A.rep _).mp hu
      refine ⟨_,B.mem _,graph x,?_⟩
      intro b hb
      obtain ⟨y,_,he⟩ := (H _).mp hb
      change opairM (A.e y) (B.e (affine a y)) = opairM (A.e x) b at he
      obtain ⟨h1,h2⟩ := opairM_inj he
      rw [← h2,A.inj h1]
  have he : ∀ x, (f ⬝ₘ A.e x) = B.e (affine a x) :=
    fun x => appM_eq_of_mem hf (graph x)
  refine ⟨f,⟨hf,?_⟩,he⟩
  intro x hx y hy z hz h
  obtain ⟨u,rfl⟩ := (A.rep x).mp hx
  obtain ⟨v,rfl⟩ := (A.rep y).mp hy
  obtain ⟨w,rfl⟩ := (A.rep z).mp hz
  rw [A.law,A.law] at h
  rw [he,he,he,B.law,B.law]
  apply congrArg B.e
  have eq := congrArg a.1 (A.inj h)
  rw [map_add,map_add] at eq
  unfold affine
  rw [add_add_add_comm (a.1 u) a.2 (a.1 v) a.2,eq,add_add_add_comm (a.1 w) (a.1 w)]

theorem decode_affine {f : M} (hf : MidMapM A.U B.U A.add B.add f) :
    ∃ a : Aff n m, ∀ x, (f ⬝ₘ A.e x) = B.e (affine a x) := by
  choose g hg using (fun x => (B.rep _).mp (appM_mem hf.1 (A.mem x)))
  have mid (x y z : Space n) (h : x+y = z+z) : g x + g y = g z + g z := by
    apply B.inj
    rw [← B.law, ← B.law,hg,hg,hg]
    exact hf.2 _ (A.mem x) _ (A.mem y) _ (A.mem z) (by rw [A.law,A.law,h])
  have sum (x y : Space n) : g x + g y = g (x+y) + g 0 := by
    let z : Space n := (2 : ℚ)⁻¹ • (x+y)
    have hz : x+y = z+z := by
      funext i
      simp only [z,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    exact (mid x y z hz).trans (mid (x+y) 0 z (by rw [add_zero,hz])).symm
  let T : Space n →+ Space m :=
    { toFun := fun x => g x - g 0
      map_zero' := sub_self _
      map_add' := by
        intro x y
        change g (x+y) - g 0 = (g x - g 0) + (g y - g 0)
        rw [sub_add_sub_comm,sum]
        abel }
  refine ⟨(T.toRatLinearMap,g 0),fun x => ?_⟩
  change (f ⬝ₘ A.e x) = B.e (g x - g 0 + g 0)
  rw [sub_add_cancel,hg]

#print axioms encode_affine
#print axioms decode_affine
end E949.Enc

