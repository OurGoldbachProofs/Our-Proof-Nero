import EncSyntax
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Enc
open E949.Iso E949.Syntax949
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    {D : M} {add : M → M → M} {had : DefFn2 M add}

theorem dim_mem {x : M} (h : x ∈ₘ syntaxUniverse D) : fstM x ∈ₘ D := by
  obtain ⟨u,v,hu,_,rfl⟩ := mem_prodM.mp h
  rwa [fstM_opairM]

theorem GeneratedM.sub {U S : M} (h : GeneratedM add had D U S)
    (wf : WellFounded (L_ZFC.Mem (M := M))) : S ⊆ₘ U := by
  have e := least_ind wf (syntaxStep_def add had)
    (P := fun p => sndM p ⊆ₘ fstM p) (fun _ _ _ _ _ _ hs => hs.1) h
  simpa only [fstM_opairM,sndM_opairM] using e

theorem decode_hull {n : ℕ} (A : Presentation M (Space n))
    (wf : WellFounded (L_ZFC.Mem (M := M))) (e : A.add = add) (S : M) :
    decode A (dyHullM A.U add had S) = dyHull (decode A S) := by
  subst add
  exact Set.ext fun x => mem_dyHullM_iff wf A S x

theorem decode_fin {n : ℕ} (A : Presentation M (Space n))
    (wf : WellFounded (L_ZFC.Mem (M := M))) {S : M} (h : IsFiniteM S) :
    Generated (decode A S) := by
  have hs : (decode A S).Finite :=
    ((finite_absolute wf S).mp h).preimage A.inj.injOn
  simpa only [Set.Finite.coe_toFinset] using Syntax949.finite hs.toFinset

def Evaluated (add : M → M → M) (p : M) :=
  sndM p ⊆ₘ fstM p ∧ ∀ (n : ℕ) (A : Presentation M (Space n)), A.U = fstM p →
    A.add = add → Generated (decode A (sndM p))

theorem eval_step (atlas : Atlas D add) (wf : WellFounded (L_ZFC.Mem (M := M)))
    (L : M) (hl : L ⊆ₘ syntaxUniverse D) (ih : ∀ y, y ∈ₘ L → Evaluated add y)
    (p : M) (h : syntaxStep add had L p) : Evaluated add p := by
  refine ⟨h.1,?_⟩
  intro n A he ha
  rcases h.2 with h|h|⟨a,b,hx,hy,ua,ub,h⟩|⟨a,hx,ua,h⟩|⟨a,f,hx,hf,h⟩|⟨a,f,hx,hf,h⟩
  · exact decode_fin A wf h
  · rw [h,← he,show decode A A.U = Set.univ from
      Set.eq_univ_of_forall (fun x => A.mem x)]
    exact Syntax949.univ n
  · have ga := (ih a hx).2 n A (he.trans ua.symm) ha
    have gb := (ih b hy).2 n A (he.trans ub.symm) ha
    rcases h with h|h
    · rw [h,show decode A (sndM a ∪ₘ sndM b) = decode A (sndM a) ∪ decode A (sndM b)
        from Set.ext fun _ => mem_unionM]
      exact ga.union gb
    · rw [h,show decode A (sndM a ∩ₘ sndM b) = decode A (sndM a) ∩ decode A (sndM b)
        from Set.ext fun _ => mem_interM]
      exact ga.inter gb
  · rw [h,← he,decode_hull A wf ha]
    exact ((ih a hx).2 n A (he.trans ua.symm) ha).hull
  · obtain ⟨m,B,be,ba⟩ := atlas.localSpace _ (dim_mem (hl a hx))
    have ok : MidMapM B.U A.U B.add A.add f := by rwa [be,he,ba,ha]
    obtain ⟨b,hb⟩ := decode_affine B A ok
    have hs : sndM a ⊆ₘ B.U := be.symm ▸ (ih a hx).1
    rw [h,decode_image B A hb hs]
    exact ((ih a hx).2 m B be ba).image b
  · obtain ⟨m,B,be,ba⟩ := atlas.localSpace _ (dim_mem (hl a hx))
    have ok : MidMapM A.U B.U A.add B.add f := by rwa [be,he,ba,ha]
    obtain ⟨b,hb⟩ := decode_affine A B ok
    rw [h,← he,decode_preimage A B hb]
    exact ((ih a hx).2 m B be ba).preimage b

theorem decode_generated (atlas : Atlas D add) (wf : WellFounded (L_ZFC.Mem (M := M)))
    {n : ℕ} (A : Presentation M (Space n)) (ha : A.add = add) {S : M}
    (hs : GeneratedM add had D A.U S) : Generated (decode A S) := by
  have ok := least_ind wf (syntaxStep_def add had) (P := Evaluated add)
    (fun L _ hl ih p _ h => eval_step atlas wf L hl ih p h) hs
  simpa only [sndM_opairM] using ok.2 n A (fstM_opairM _ _).symm ha

#print axioms decode_generated
end E949.Enc
