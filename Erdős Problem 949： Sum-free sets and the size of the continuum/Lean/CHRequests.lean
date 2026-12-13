import CHStage
import CHClosureFamily

/-! Closure under requests parametrized by two countable sets of coordinates
and one additional coordinate. No external elementary substructure or external
enumeration of the model's countable sets is needed. -/

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder

namespace E949.CHStage

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem defined_set {f : M → M} (h : Def2 M (fun x y => y ∈ₘ f x)) :
    DefFn1 M f := by
  apply Def2.iff_of_equiv (R := fun x S => ∀ z, z ∈ₘ S ↔ z ∈ₘ f x)
  · intro x S
    exact ⟨fun eq => extM (fun z => (eq z).symm),fun eq z => by rw [eq]⟩
  · exact Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).iff (Def3.of_def2_02 h))

theorem product_def {A B : M → M} (ha : DefFn1 M A) (hb : DefFn1 M B) :
    DefFn1 M (fun x => A x ×ₘ B x) := by
  have h4 : Definable M (fun xs : Fin 4 → M =>
      xs 2 ∈ₘ A (xs 0) ∧ xs 3 ∈ₘ B (xs 0) ∧ opairM (xs 2) (xs 3) = xs 1) :=
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![0,2] : Fin 2 → Fin 4)) (CH.family_mem_def ha))).and
    ((Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![0,3] : Fin 2 → Fin 4)) (CH.family_mem_def hb))).and
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![2,3,1] : Fin 3 → Fin 4)) defFn2_opairM)))
  have h3 : Def3 M (fun x p a => ∃ b, a ∈ₘ A x ∧ b ∈ₘ B x ∧ opairM a b = p) :=
    (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  apply defined_set
  apply (Def2.ex_of_def3 h3).iff_of_equiv
  intro x p
  rw [mem_prodM]
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    exact ⟨a,ha,b,hb,rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨a,b,ha,hb,rfl⟩

theorem image_def {f : M → M} (hf : DefFn1 M f) :
    DefFn1 M (fun H => imageM H hf) := by
  apply defined_set
  apply (Def2.ex_of_def3 ((Def3.of_def2_02 Def2.mem.swap).and
    (Def3.of_def2_12 (Def2.swap hf)))).iff_of_equiv
  exact fun _ _ => (mem_imageM hf).symm

noncomputable def smallSub (H : M) : M :=
  sepM (powersetM H) (Def1.of_def2_right (omegaM M) def2_cardLeM)

theorem mem_smallSub {A H : M} : A ∈ₘ smallSub H ↔ A ⊆ₘ H ∧ CardLeM A (omegaM M) := by
  rw [smallSub,mem_sepM,mem_powersetM]

theorem smallSub_def : DefFn1 M (smallSub (M := M)) := by
  apply defined_set
  exact ((def2_subM.swap).and (Def2.of_def1_right
    (Def1.of_def2_right (omegaM M) def2_cardLeM))).iff_of_equiv fun _ _ => mem_smallSub.symm

theorem smallSub_bound {κ H : M} (hκ : IsInfCardinalM κ)
    (hexp : CardLeM (funsM (omegaM M) H) κ) :
    CardLeM (smallSub H) κ := by
  have hr := image_bound defFn1_ranM hexp
  have he := cardLeM_trans (CH.countable_singleton (emptyM M)) (cardLeM_of_subM hκ.2)
  apply cardLeM_trans _ (cardLeM_union hκ he hr)
  apply cardLeM_of_subM
  intro A ha
  obtain ⟨sub,count⟩ := mem_smallSub.mp ha
  rw [mem_unionM]
  by_cases ne : ∃ a, a ∈ₘ A
  · obtain ⟨g,hg,surj⟩ := exists_surj_of_cardLeM count ne
    have hg' : IsFuncM g (omegaM M) H := by
      constructor
      · intro p hp
        obtain ⟨a,ha,b,hb,rfl⟩ := mem_prodM.mp (hg.1 p hp)
        exact opairM_mem_prodM.mpr ⟨ha,sub b hb⟩
      · intro i hi
        obtain ⟨a,ha,hp,uniq⟩ := hg.2 i hi
        exact ⟨a,sub a ha,hp,uniq⟩
    right
    refine (mem_imageM defFn1_ranM).mpr ⟨g,mem_funsM.mpr hg',?_⟩
    apply extM
    intro y
    rw [range_iff hg]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact appM_mem hg hi
    · exact surj y
  · exact .inl (mem_pairM.mpr (.inl (eq_emptyM_iff.mpr (fun a ha => ne ⟨a,ha⟩))))

noncomputable def parameters (H : M) : M := (smallSub H ×ₘ smallSub H) ×ₘ H

theorem parameters_def : DefFn1 M (parameters (M := M)) :=
  product_def (B := fun x => x) (product_def smallSub_def smallSub_def) Def2.eq

theorem parameters_mono {H R : M} (sub : H ⊆ₘ R) : parameters H ⊆ₘ parameters R := by
  intro p hp
  obtain ⟨q,hq,d,hd,rfl⟩ := mem_prodM.mp hp
  obtain ⟨A,ha,B,hb,rfl⟩ := mem_prodM.mp hq
  have lift : ∀ C, C ∈ₘ smallSub H → C ∈ₘ smallSub R := by
    intro C hc
    exact mem_smallSub.mpr ⟨subM_trans (mem_smallSub.mp hc).1 sub,(mem_smallSub.mp hc).2⟩
  exact opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨lift _ ha,lift _ hb⟩,sub d hd⟩

theorem requests {κ R X : M} (hκ : IsInfCardinalM κ)
    (large : CardLeM (succCardM (omegaM M)) κ) (sub : X ⊆ₘ R) (seed : CardLeM X κ)
    (hexp : ∀ H : M, CardLeM H κ → CardLeM (funsM (omegaM M) H) κ)
    {Q : M → M → Prop} (hQ : Def2 M Q) :
    ∃ W : M, X ⊆ₘ W ∧ W ⊆ₘ R ∧ CardLeM W κ ∧
      ∀ A B d : M, A ⊆ₘ W → CardLeM A (omegaM M) → B ⊆ₘ W → CardLeM B (omegaM M) →
        d ∈ₘ W → (∃ y, y ∈ₘ R ∧ Q (opairM (opairM A B) d) y) →
          ∃ y, y ∈ₘ W ∧ Q (opairM (opairM A B) d) y := by
  have hω : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal,subM_refl _⟩
  have exists_def : Def1 M (fun p => ∃ y, y ∈ₘ R ∧ Q p y) :=
    Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const R)).and hQ)
  have total : ∀ p, p ∈ₘ parameters R →
      ∃ y, y ∈ₘ R ∧ ((∃ z, z ∈ₘ R ∧ Q p z) → Q p y) := by
    intro p hp
    by_cases h : ∃ z, z ∈ₘ R ∧ Q p z
    · obtain ⟨z,hz,hq⟩ := h
      exact ⟨z,hz,fun _ => hq⟩
    · obtain ⟨_,_,d,hd,_⟩ := mem_prodM.mp hp
      exact ⟨d,hd,fun hn => (h hn).elim⟩
  obtain ⟨pick,hpick,hchosen⟩ := CH.select_internal (parameters R) R
    ((Def2.of_def1_left exists_def).imp hQ) total
  let step : M → M := fun H => imageM (parameters H) hpick
  have defStep : DefFn1 M step := parameters_def.comp (image_def hpick)
  have cap : ∀ H : M, H ⊆ₘ R → CardLeM H κ → step H ⊆ₘ R ∧ CardLeM (step H) κ := by
    intro H hs hc
    have hn := smallSub_bound hκ (hexp H hc)
    refine ⟨?_,image_bound hpick (cardLeM_prod hκ (cardLeM_prod hκ hn hn) hc)⟩
    intro y hy
    obtain ⟨p,hp,rfl⟩ := (mem_imageM hpick).mp hy
    exact (hchosen p (parameters_mono hs p hp)).1
  obtain ⟨W,hx,hw,cw,closed⟩ := close hω hκ large sub seed defStep cap
  refine ⟨W,hx,hw,cw,?_⟩
  intro A B d ha ca hb cb hd query
  have count := cardLeM_union hω (cardLeM_union hω ca cb) (CH.countable_singleton d)
  have hsub : ((A ∪ₘ B) ∪ₘ pairM d d) ⊆ₘ W := by
    intro y hy
    rcases mem_unionM.mp hy with hab|dd
    · exact (mem_unionM.mp hab).elim (ha y) (hb y)
    · rcases mem_pairM.mp dd with rfl|rfl <;> exact hd
  obtain ⟨H,hs,wh,hs'⟩ := closed _ hsub count
  have p : opairM (opairM A B) d ∈ₘ parameters H := by
    apply opairM_mem_prodM.mpr
    refine ⟨opairM_mem_prodM.mpr ⟨mem_smallSub.mpr ⟨?_,ca⟩,mem_smallSub.mpr ⟨?_,cb⟩⟩,
      hs d (mem_unionM.mpr (.inr (mem_pairM.mpr (.inl rfl))))⟩
    · exact fun x hx => hs x (mem_unionM.mpr (.inl (mem_unionM.mpr (.inl hx))))
    · exact fun x hx => hs x (mem_unionM.mpr (.inl (mem_unionM.mpr (.inr hx))))
  exact ⟨_,hs' _ ((mem_imageM hpick).mpr ⟨_,p,rfl⟩),
    (hchosen _ (parameters_mono (subM_trans wh hw) _ p)).2 query⟩

#print axioms requests
end E949.CHStage
