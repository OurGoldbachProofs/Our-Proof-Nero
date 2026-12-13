import CHRequests
import CHFunMono

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder

namespace E949.CHStage

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

private theorem colour_def {colour : M → M → M → Prop} (hc : Def3 M colour) :
    Def2 M (fun p y => ¬ y ∈ₘ sndM (fstM p) ∧
      ∀ x, x ∈ₘ fstM (fstM p) → colour x y (sndM p)) := by
  have h4 : Definable M (fun xs : Fin 4 → M =>
      sndM (xs 0) = xs 3 ∧ colour (xs 2) (xs 1) (xs 3)) :=
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![0,3] : Fin 2 → Fin 4)) defFn1_sndM)).and
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![2,1,3] : Fin 3 → Fin 4)) hc))
  have h3 : Def3 M (fun p y x => ∃ d, sndM p = d ∧ colour x y d) :=
    (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h : Def3 M (fun p y x => colour x y (sndM p)) :=
    h3.iff_of_equiv fun p y x => by simp
  exact (CH.family_mem_def (defFn1_fstM.comp defFn1_sndM)).not.and
    (Def2.all_of_def3 ((Def3.of_def2_02
      (CH.family_mem_def (defFn1_fstM.comp defFn1_fstM))).imp h))

/-- A point outside W witnesses the existence of every requested colour
pattern on the indicated countable subset of W. -/
theorem reflection {χ R : M} (hχ : IsInfCardinalM χ)
    (large : CardLeM (succCardM (omegaM M)) χ) (seed : χ ⊆ₘ R) (strict : ¬ CardLeM R χ)
    (hexp : CardLeM (funsM (omegaM M) χ) χ)
    {colour : M → M → M → Prop} (hc : Def3 M colour) :
    ∃ W β : M, χ ⊆ₘ W ∧ W ⊆ₘ R ∧ CardLeM W χ ∧ β ∈ₘ R ∧ ¬ β ∈ₘ W ∧
      ∀ B d : M, B ⊆ₘ W → CardLeM B (omegaM M) → d ∈ₘ W →
        ∃ y : M, y ∈ₘ W ∧ ¬ y ∈ₘ B ∧ ∀ x, x ∈ₘ B → colour x β d → colour x y d := by
  obtain ⟨W,hw,sub,bound,inside⟩ := requests hχ large seed (cardLeM_refl χ)
    (fun _ h => cardLeM_trans (funs_mono h) hexp) (colour_def hc)
  have outside : ∃ β, β ∈ₘ R ∧ ¬ β ∈ₘ W := by
    by_contra h
    exact strict (cardLeM_trans (cardLeM_of_subM
      (fun x hx => Classical.byContradiction (fun hn => h ⟨x,hx,hn⟩))) bound)
  obtain ⟨β,hβ,ne⟩ := outside
  refine ⟨W,β,hw,sub,bound,hβ,ne,?_⟩
  intro B d hb cb hd
  have hdef : Def1 M (fun x => colour x β d) :=
    Def1.of_def2_right β (Def2.of_def3_third d hc)
  let A := sepM B hdef
  have ha : A ⊆ₘ B := sepM_sub hdef
  have h := inside A B d (subM_trans ha hb) (cardLeM_trans (cardLeM_of_subM ha) cb) hb cb hd
  simp only [fstM_opairM,sndM_opairM] at h
  obtain ⟨y,hy,avoid,agree⟩ := h ⟨β,hβ,fun e => ne (hb β e),fun x hx => ((mem_sepM hdef).mp hx).2⟩
  exact ⟨y,hy,avoid,fun x hx same => agree x ((mem_sepM hdef).mpr ⟨hx,same⟩)⟩

/-- Pick two distinct unused coordinates in W. The first lies in the large
colour class and the second realizes the required pattern on earlier points. -/
theorem pair_extension {W β d : M} {colour : M → M → M → Prop}
    (frequent : ∀ B : M, B ⊆ₘ W → CardLeM B (omegaM M) →
      ∃ x, x ∈ₘ W ∧ ¬ x ∈ₘ B ∧ colour x β d)
    (reflecting : ∀ B : M, B ⊆ₘ W → CardLeM B (omegaM M) →
      ∃ y, y ∈ₘ W ∧ ¬ y ∈ₘ B ∧ ∀ x, x ∈ₘ B → colour x β d → colour x y d)
    (B : M) (sub : B ⊆ₘ W) (count : CardLeM B (omegaM M)) :
    ∃ x y : M, x ∈ₘ W ∧ y ∈ₘ W ∧ x ≠ y ∧ ¬ x ∈ₘ B ∧ ¬ y ∈ₘ B ∧ colour x β d ∧
      ∀ z, z ∈ₘ B → colour z β d → colour z y d := by
  obtain ⟨x,hx,nx,cx⟩ := frequent B sub count
  have enlarged : (B ∪ₘ pairM x x) ⊆ₘ W := by
    intro z hz
    rcases mem_unionM.mp hz with h|h
    · exact sub z h
    · rcases mem_pairM.mp h with rfl|rfl <;> exact hx
  obtain ⟨y,hy,ny,agree⟩ := reflecting _ enlarged
    (cardLeM_union ⟨omegaM_isCardinal,subM_refl _⟩ count (CH.countable_singleton x))
  exact ⟨x,y,hx,hy,fun e => ny (mem_unionM.mpr (.inr (mem_pairM.mpr (.inl e.symm)))),
    nx,fun h => ny (mem_unionM.mpr (.inl h)),cx,
    fun z h => agree z (mem_unionM.mpr (.inl h))⟩

#print axioms reflection
#print axioms pair_extension
end E949.CHStage
