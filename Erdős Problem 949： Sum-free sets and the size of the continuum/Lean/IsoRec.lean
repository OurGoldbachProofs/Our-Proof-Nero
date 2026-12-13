import CHSelect
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder

namespace E949.Iso
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

theorem mem_prefix {κ U f i z : N} (hf : IsFuncM f κ (powersetM U)) (hi : i ⊆ₘ κ) :
    z ∈ₘ sUnionM (ranM (restrictM f i)) ↔ ∃ j, j ∈ₘ i ∧ z ∈ₘ (f ⬝ₘ j) := by
  have hr := isFuncM_restrict hf hi
  constructor
  · intro hz
    obtain ⟨B,hB,hzB⟩ := mem_sUnionM.mp hz
    obtain ⟨j,hj⟩ := mem_ranM.mp hB
    have hji := (opairM_mem_prodM.mp (hr.1 _ hj)).1
    refine ⟨j,hji,?_⟩
    rwa [← appM_restrict hf hi hji,appM_eq_of_mem hr hj]
  · rintro ⟨j,hji,hz⟩
    apply mem_sUnionM.mpr
    refine ⟨_,mem_ranM.mpr ⟨j,opairM_appM_mem hr hji⟩,?_⟩
    rwa [appM_restrict hf hi hji]

private theorem step_def {P : N → N → N → Prop} (hp : Def3 N P) :
    Def2 N (fun f K => P (domM f) (sUnionM (ranM f)) K) := by
  have h4 : Definable N (fun a : Fin 4 → N =>
      domM (a 0) = a 3 ∧ P (a 3) (a 2) (a 1)) :=
    (Definable.reindex (g := (![0,3] : Fin 2 → Fin 4)) defFn1_domM).and
      (Definable.reindex (g := (![3,2,1] : Fin 3 → Fin 4)) hp)
  have h3 : Def3 N (fun f K H => P (domM f) H K) := by
    exact (Definable.ex h4).iff_of_equiv fun a => by simp [Fin.snoc]; rfl
  have hu : DefFn1 N (fun f => sUnionM (ranM f)) := defFn1_ranM.comp defFn1_sUnionM
  exact (Def2.ex_of_def3 ((Def3.of_def2_02 hu).and h3)).iff_of_equiv fun f K => by simp

/-- Internal recursion over partial graphs. At each stage choose an allowed
subset of U if there is one, and the empty set otherwise. -/
theorem recursion {κ U : N} (hk : IsOrdinalM κ) {P : N → N → N → Prop} (hp : Def3 N P) :
    ∃ f : N, IsFuncM f κ (powersetM U) ∧
      ∀ i, i ∈ₘ κ → ∀ H : N, H = sUnionM (ranM (restrictM f i)) →
        (∃ K : N, K ⊆ₘ U ∧ P i H K) → P i H (f ⬝ₘ i) := by
  have nonemp : Def1 N (fun X => ∃ y : N, y ∈ₘ X) := Def1.ex_of_def2 Def2.mem.swap
  have pick : Def2 N (fun X K => ((∃ y : N, y ∈ₘ X) → K ∈ₘ X) ∧
      (¬ (∃ y : N, y ∈ₘ X) → K = emptyM N)) :=
    ((Def2.of_def1_left nonemp).imp Def2.mem.swap).and
      ((Def2.of_def1_left nonemp.not).imp (Def2.of_def1_right (Def1.eq_const _)))
  obtain ⟨choose,hc,choice⟩ := CH.select_internal (powersetM (powersetM U)) (powersetM U) pick (by
    intro X hx
    by_cases h : ∃ y : N, y ∈ₘ X
    · obtain ⟨y,hy⟩ := h
      exact ⟨y,mem_powersetM.mp hx _ hy,fun _ => hy,fun hn => (hn ⟨y,hy⟩).elim⟩
    · exact ⟨emptyM N,mem_powersetM.mpr (emptyM_sub _),fun he => (h he).elim,fun _ => rfl⟩)
  let options := fun f => sepM (powersetM U) (Def1.of_def2_left f (step_def hp))
  have ho : DefFn1 N options := CH.fiber_def (powersetM U) (step_def hp)
  have total := fun f => choice (options f) (mem_powersetM.mpr (sepM_sub _))
  obtain ⟨f,hf⟩ := transfinite_rec (ho.comp hc) κ hk
  have bound : ranM f ⊆ₘ powersetM U := by
    intro y hy
    obtain ⟨i,hi⟩ := mem_ranM.mp hy
    have hik := (opairM_mem_prodM.mp (hf.2.1.1 _ hi)).1
    rw [← appM_eq_of_mem hf.2.1 hi, hf.2.2 i hik]
    exact (total _).1
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro p h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prodM.mp (hf.2.1.1 _ h)
    exact opairM_mem_prodM.mpr ⟨hx,bound y hy⟩
  · intro x hx
    obtain ⟨y,hy,hm,hu⟩ := hf.2.1.2 x hx
    exact ⟨y,bound y hy,hm,hu⟩
  · rintro i hi _ rfl ⟨K,hK,h⟩
    have hd := domM_eq_of_isFuncM (isFuncM_restrict hf.2.1 (hk.1 i hi))
    have hK' : K ∈ₘ options (restrictM f i) :=
      (mem_sepM (Def1.of_def2_left (restrictM f i) (step_def hp))).mpr
        ⟨mem_powersetM.mpr hK,by rwa [hd]⟩
    have ht := (total (restrictM f i)).2.1 ⟨K,hK'⟩
    have he := ((mem_sepM (Def1.of_def2_left (restrictM f i) (step_def hp))).mp ht).2
    rw [hd] at he
    rw [hf.2.2 i hi]
    exact he

#print axioms mem_prefix
#print axioms recursion
end E949.Iso
