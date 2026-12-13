import EncColor
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Constructible
open scoped FirstOrder
namespace E949.Double
open E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
noncomputable section

private def graph {v : M → M → M} (hv : DefFn2 M v) (n e : M) :=
  imageM n (id_def.comp2 (hv.fix_left e) defFn2_opairM)

private theorem mem_graph {v : M → M → M} (hv : DefFn2 M v) {n e t : M} :
    t ∈ₘ graph hv n e ↔ ∃ i, i ∈ₘ n ∧ opairM i (v e i) = t :=
  mem_imageM _

private theorem graph_def {v : M → M → M} (hv : DefFn2 M v)
    {size enum : M → M} (hs : DefFn1 M size) (he : DefFn1 M enum) :
    DefFn1 M (fun p => graph hv (size p) (enum p)) := by
  have val : Def3 M (fun p t i => opairM i (v (enum p) i) = t) := by
    apply curry₃
    have i := defFn1_sndM (M := M)
    have e := (defFn1_fstM.comp defFn1_fstM).comp he
    exact (i.comp2 (e.comp2 i hv) defFn2_opairM).eq_fn (defFn1_fstM.comp defFn1_sndM)
  have contains : Def2 M (fun p t => t ∈ₘ graph hv (size p) (enum p)) :=
    (Def2.ex_of_def3 ((Def3.of_def2_02 (CH.family_mem_def hs)).and val)).iff_of_equiv
      fun _ _ => (mem_graph hv).symm
  exact (Def2.all_of_def3 ((Def3.of_def2_02 contains).iff
    (Def3.of_def2_12 Def2.mem.swap))).iff_of_equiv fun p B =>
      ⟨fun h => extM h,by rintro rfl x; exact Iff.rfl⟩

private theorem graph_mem {v : M → M → M} (hv : DefFn2 M v) {n e A B : M}
    (fin : IsFiniteM n) (sub : n ⊆ₘ A) (maps : ∀ i, i ∈ₘ n → v e i ∈ₘ B) :
    graph hv n e ∈ₘ finSubM (A ×ₘ B) := by
  apply mem_finSubM.mpr
  constructor
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := (mem_graph hv).mp ht
    exact opairM_mem_prodM.mpr ⟨sub _ hi,maps _ hi⟩
  · apply isFiniteM_iff_cardM_mem_omegaM.mpr
    have h : CardLeM (graph hv n e) n :=
      cardLeM_imageM n (id_def.comp2 (hv.fix_left e) defFn2_opairM)
    have hn := isFiniteM_iff_cardM_mem_omegaM.mp fin
    rcases (ord_sub_iff (cardM_isCardinal _).1 (cardM_isCardinal n).1).mp
        (cardM_le_iff.mpr h) with lt|eq
    · exact omegaM_isOrdinal.1 _ hn _ lt
    · rwa [eq]

private theorem graph_eq {v : M → M → M} (hv : DefFn2 M v) {n e n' e' : M}
    (eq : graph hv n e = graph hv n' e') :
    ∀ i, i ∈ₘ n → v e i = v e' i := by
  intro i hi
  have hh : opairM i (v e i) ∈ₘ graph hv n' e' :=
    eq ▸ (mem_graph hv).mpr ⟨i,hi,rfl⟩
  obtain ⟨j,_,hj⟩ := (mem_graph hv).mp hh
  obtain ⟨rfl,h⟩ := opairM_inj hj
  exact h.symm

variable {rank : M → M → M} {height : M → M}
    (hr : DefFn2 M rank) (hh : DefFn1 M height)

include hh in
private theorem height_def : DefFn2 M (fun e i => height (e ⬝ₘ i)) :=
  fn₂ ((defFn1_fstM.comp2 defFn1_sndM defFn2_appM).comp hh)

include hr in
private theorem rank_def : DefFn2 M (fun e t => rank (e ⬝ₘ fstM t) (e ⬝ₘ sndM t)) :=
  fn₂ ((defFn1_fstM.comp2 (defFn1_sndM.comp defFn1_fstM) defFn2_appM).comp2
    (defFn1_fstM.comp2 (defFn1_sndM.comp defFn1_sndM) defFn2_appM) hr)

def exactTable (n e : M) :=
  opairM (graph (height_def hh) n e) (graph (rank_def hr) (n ×ₘ n) e)

theorem def_exactTable {size enum : M → M} (hs : DefFn1 M size) (he : DefFn1 M enum) :
    DefFn1 M (fun p => exactTable hr hh (size p) (enum p)) :=
  (graph_def (height_def hh) hs he).comp2
    (graph_def (rank_def hr) (hs.comp2 hs defFn2_prodM) he) defFn2_opairM

def tablePalette (M : Type*) [L_ZFC.Structure M] [M ⊨ ZFC] :=
  finSubM (omegaM M ×ₘ succCardM (omegaM M)) ×ₘ
    finSubM ((omegaM M ×ₘ omegaM M) ×ₘ succCardM (omegaM M))

theorem tablePalette_bound (M : Type*) [L_ZFC.Structure M] [M ⊨ ZFC] :
    CardLeM (tablePalette M) (succCardM (omegaM M)) := by
  have s := succCardM_spec (M := M) omegaM_isCardinal
  have o : IsInfCardinalM (succCardM (omegaM M)) := ⟨s.1,s.1.1.1 _ s.2.2.1⟩
  have w := cardLeM_of_subM o.2
  exact cardLeM_prod o (cardLeM_finSubM o (cardLeM_prod o w (cardLeM_refl _)))
    (cardLeM_finSubM o (cardLeM_prod o (cardLeM_prod o w w) (cardLeM_refl _)))

theorem table_mem {n e : M} (hn : n ∈ₘ omegaM M)
    (hH : ∀ i, i ∈ₘ n → height (e ⬝ₘ i) ∈ₘ succCardM (omegaM M))
    (hR : ∀ i j, i ∈ₘ n → j ∈ₘ n → rank (e ⬝ₘ i) (e ⬝ₘ j) ∈ₘ succCardM (omegaM M)) :
    exactTable hr hh n e ∈ₘ tablePalette M := by
  have fin : IsFiniteM n := ⟨n,hn,cardEqM_refl _⟩
  have sub := omegaM_isOrdinal.1 n hn
  refine opairM_mem_prodM.mpr ⟨graph_mem (height_def hh) fin sub hH,
    graph_mem (rank_def hr) (isFiniteM_prod fin fin) ?_ ?_⟩
  · intro t ht
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_prodM.mp ht
    exact opairM_mem_prodM.mpr ⟨sub i hi,sub j hj⟩
  · intro t ht
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_prodM.mp ht
    simpa only [fstM_opairM,sndM_opairM] using hR i j hi hj

theorem table_eq {n e n' e' : M} (eq : exactTable hr hh n e = exactTable hr hh n' e') :
    (∀ i, i ∈ₘ n → height (e ⬝ₘ i) = height (e' ⬝ₘ i)) ∧
    (∀ i j, i ∈ₘ n → j ∈ₘ n → rank (e ⬝ₘ i) (e ⬝ₘ j) = rank (e' ⬝ₘ i) (e' ⬝ₘ j)) := by
  obtain ⟨a,b⟩ := opairM_inj eq
  refine ⟨graph_eq (height_def hh) a,?_⟩
  intro i j hi hj
  have h := graph_eq (rank_def hr) b (opairM i j) (opairM_mem_prodM.mpr ⟨hi,hj⟩)
  simpa only [fstM_opairM,sndM_opairM] using h

#print axioms def_exactTable
#print axioms tablePalette_bound
#print axioms table_mem
#print axioms table_eq
end
end E949.Double
