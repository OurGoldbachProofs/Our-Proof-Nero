import PrepTowerSeq
import EncDef
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model E949.Enc E949.PrepTower Erdos1127.Constructible
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem decoder_fin_def : DefFn1 M (finSubM (M := M)) := by
  apply Def2.iff_of_equiv (R := fun X A => ∀ y, y ∈ₘ A ↔ y ⊆ₘ X ∧ IsFiniteM y)
  · intro X A
    constructor
    · intro h
      exact extM (fun y => mem_finSubM.trans (h y).symm)
    · rintro rfl y
      exact mem_finSubM
  exact Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).iff
    ((Def3.of_def2_02 def2_subM.swap).and (Def3.of_def1_2 def1_isFiniteM)))

theorem decoder_size (B : M) (h : index M ⊆ₘ B) :
    CardLeM (finSubM B ×ₘ index M) B := by
  have a := cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq B))
  have b := cardLeM_trans (cardLeM_of_subM h) a
  have c : IsInfCardinalM (cardM B) :=
    ⟨cardM_isCardinal _,(cardLeM_iff_subM omegaM_isCardinal (cardM_isCardinal _)).mp
      (cardLeM_trans (cardLeM_of_subM (indexOrd.1 _ (succCardM_spec omegaM_isCardinal).2.2.1)) b)⟩
  exact cardLeM_trans (cardLeM_prod c (cardLeM_finSubM c a) b)
    (cardLeM_of_cardEqM (cardM_cardEq B))

theorem decoder (K : M) {b : M → M} (db : DefFn1 M b)
    (hb : ∀ i, i ∈ₘ index M → b i ∈ₘ K)
    (large : ∀ i, i ∈ₘ index M → index M ⊆ₘ b i) (ord : IsOrdinalM K) :
    ∃ f : M → M, DefFn1 M f ∧ ∀ i, i ∈ₘ index M →
      IsFuncM (f i) (b i) (finSubM (b i) ×ₘ index M) ∧
      ∀ y, y ∈ₘ (finSubM (b i) ×ₘ index M) → ∃ v, v ∈ₘ b i ∧ ((f i) ⬝ₘ v) = y := by
  let Q := fun i f : M => IsFuncM f (b i) (finSubM (b i) ×ₘ index M) ∧
    ∀ y, y ∈ₘ (finSubM (b i) ×ₘ index M) → ∃ v, v ∈ₘ b i ∧ (f ⬝ₘ v) = y
  have d := (db.comp decoder_fin_def).comp2 (DefFn1.const (index M)) defFn2_prodM
  have dq : Def2 M Q := by
    apply curry₂
    have x := defFn1_fstM (M := M)
    have y := defFn1_sndM (M := M)
    apply (comp₃ def3_isFuncM y (x.comp db) (x.comp d)).and
    apply all_def
    apply (comp₂ Def2.mem y (x.comp (x.comp d))).imp
    apply ex_def
    exact (comp₂ Def2.mem y (x.comp (x.comp (x.comp db)))).and
      (((x.comp (x.comp y)).comp2 y defFn2_appM).eq_fn (x.comp y))
  obtain ⟨f,df,good⟩ := CH.select_internal (index M)
    (powersetM (K ×ₘ (finSubM K ×ₘ index M))) dq (by
    intro i hi
    have e : opairM (emptyM M) (omegaM M) ∈ₘ (finSubM (b i) ×ₘ index M) :=
      opairM_mem_prodM.mpr ⟨mem_finSubM.mpr ⟨emptyM_sub _,isFiniteM_empty⟩,
        (succCardM_spec omegaM_isCardinal).2.2.1⟩
    obtain ⟨g,hg,onto⟩ := exists_surj_of_cardLeM (decoder_size _ (large i hi)) ⟨_,e⟩
    refine ⟨g,mem_powersetM.mpr ?_,hg,onto⟩
    have s := ord.1 _ (hb i hi)
    intro p hp
    obtain ⟨v,hv,y,hy,rfl⟩ := mem_prodM.mp (hg.1 p hp)
    obtain ⟨r,hr,a,ha,rfl⟩ := mem_prodM.mp hy
    exact opairM_mem_prodM.mpr ⟨s _ hv,opairM_mem_prodM.mpr
      ⟨mem_finSubM.mpr ⟨subM_trans (mem_finSubM.mp hr).1 s,(mem_finSubM.mp hr).2⟩,ha⟩⟩)
  exact ⟨f,df,fun i hi => (good i hi).2⟩

#print axioms decoder
end E949.Prep

