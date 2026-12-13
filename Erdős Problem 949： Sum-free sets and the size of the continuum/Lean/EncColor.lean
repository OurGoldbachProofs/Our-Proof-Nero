import EncDef
import LargeDeltaGroup
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Cohen Erdos1127.Constructible
open scoped FirstOrder
namespace E949.Enc.Colors
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
noncomputable section

variable {size enum : M → M} (hs : DefFn1 M size) (he : DefFn1 M enum)
    {R : M → M → M → Prop} (hr : Def3 M R)
def triple (x y z : M) := opairM (opairM x y) z
def test (size enum : M → M) (R : M → M → M → Prop) (p t : M) :=
  fstM (fstM t) ∈ₘ size p ∧ sndM (fstM t) ∈ₘ size p ∧ sndM t ∈ₘ size p ∧
  R (enum p ⬝ₘ fstM (fstM t)) (enum p ⬝ₘ sndM (fstM t)) (enum p ⬝ₘ sndM t)

include hs he hr in
theorem test_def : Def2 M (test size enum R) := by
  apply curry₂
  unfold test
  have n := defFn1_fstM.comp hs
  have f := defFn1_fstM.comp he
  have x := (defFn1_sndM.comp defFn1_fstM).comp (defFn1_fstM (M := M))
  have y := (defFn1_sndM.comp defFn1_fstM).comp (defFn1_sndM (M := M))
  have z := defFn1_sndM.comp (defFn1_sndM (M := M))
  exact (comp₂ Def2.mem x n).and ((comp₂ Def2.mem y n).and ((comp₂ Def2.mem z n).and
    (comp₃ hr (f.comp2 x defFn2_appM) (f.comp2 y defFn2_appM) (f.comp2 z defFn2_appM))))

def cube (A : M) := (A ×ₘ A) ×ₘ A
def tag (p : M) := sepM (cube (omegaM M)) (Def1.of_def2_left p (test_def hs he hr))

theorem tag_def : DefFn1 M (tag hs he hr) := CH.fiber_def _ (test_def hs he hr)

theorem tag_small {p : M} (hp : size p ∈ₘ omegaM M) :
    tag hs he hr p ∈ₘ finSubM (cube (omegaM M)) := by
  have h : IsFiniteM (size p) := ⟨_,hp,cardEqM_refl _⟩
  refine mem_finSubM.mpr ⟨sepM_sub _,isFiniteM_of_subM ?_ (isFiniteM_prod (isFiniteM_prod h h) h)⟩
  intro t ht
  obtain ⟨hc,ht⟩ := (mem_sepM _).mp ht
  obtain ⟨u,hu,v,_,rfl⟩ := mem_prodM.mp hc
  obtain ⟨x,_,y,_,rfl⟩ := mem_prodM.mp hu
  simp only [test,fstM_opairM,sndM_opairM] at ht
  exact opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨ht.1,ht.2.1⟩,ht.2.2.1⟩


theorem tag_read {p x y z : M} (hp : size p ∈ₘ omegaM M)
    (hx : x ∈ₘ size p) (hy : y ∈ₘ size p) (hz : z ∈ₘ size p) :
    triple x y z ∈ₘ tag hs he hr p ↔ R (enum p ⬝ₘ x) (enum p ⬝ₘ y) (enum p ⬝ₘ z) := by
  have sub := omegaM_isOrdinal.1 _ hp
  have ht : triple x y z ∈ₘ cube (omegaM M) :=
    opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨sub _ hx,sub _ hy⟩,sub _ hz⟩
  rw [tag,mem_sepM,and_iff_right ht]
  simp only [test,triple,fstM_opairM,sndM_opairM,hx,hy,hz,true_and]

def marking (size enum : M → M) (p t : M) :=
  sndM t ∈ₘ size p ∧ (enum p ⬝ₘ sndM t) = fstM t

include hs he in
theorem mark_def : Def2 M (marking size enum) := by
  apply curry₂
  have y := defFn1_sndM.comp (defFn1_sndM (M := M))
  exact (comp₂ Def2.mem y (defFn1_fstM.comp hs)).and
    (((defFn1_fstM.comp he).comp2 y defFn2_appM).eq_fn (defFn1_sndM.comp defFn1_fstM))

def mark (r p : M) := sepM (r ×ₘ omegaM M) (Def1.of_def2_left p (mark_def hs he))

theorem mark_fn (r : M) : DefFn1 M (mark hs he r) := CH.fiber_def _ (mark_def hs he)

theorem mark_small {p r : M} (hp : size p ∈ₘ omegaM M) (fr : IsFiniteM r) :
    mark hs he r p ∈ₘ finSubM (r ×ₘ omegaM M) := by
  refine mem_finSubM.mpr ⟨sepM_sub _,isFiniteM_of_subM ?_
    (isFiniteM_prod fr (show IsFiniteM (size p) from ⟨_,hp,cardEqM_refl _⟩))⟩
  intro t ht
  obtain ⟨hc,ht⟩ := (mem_sepM _).mp ht
  obtain ⟨x,hx,y,_,rfl⟩ := mem_prodM.mp hc
  simp only [marking,fstM_opairM,sndM_opairM] at ht
  exact opairM_mem_prodM.mpr ⟨hx,ht.1⟩

theorem mark_read {p r x i : M} (hp : size p ∈ₘ omegaM M)
    (hx : x ∈ₘ r) (hi : i ∈ₘ size p) :
    opairM x i ∈ₘ mark hs he r p ↔ (enum p ⬝ₘ i) = x := by
  have ht := opairM_mem_prodM.mpr ⟨hx,omegaM_isOrdinal.1 _ hp _ hi⟩
  rw [mark,mem_sepM,and_iff_right ht]
  simp only [marking,fstM_opairM,sndM_opairM,hi,true_and]


def palette (r L : M) :=
  omegaM M ×ₘ (L ×ₘ (finSubM (r ×ₘ omegaM M) ×ₘ
    (finSubM (cube (omegaM M)) ×ₘ finSubM (cube (omegaM M)))))

theorem palette_small {r L : M} (fr : IsFiniteM r) (fl : CardLeM L (omegaM M)) :
    CardLeM (palette r L) (omegaM M) := by
  have o : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal,subM_refl _⟩
  have w := cardLeM_of_subM (subM_refl (omegaM M))
  have a := cardLeM_finSubM o (cardLeM_prod o (cardLeM_omega_of_isFiniteM fr) w)
  have b := cardLeM_finSubM o (cardLeM_prod o (cardLeM_prod o w w) w)
  exact cardLeM_prod o w (cardLeM_prod o fl (cardLeM_prod o a (cardLeM_prod o b b)))

variable {T : M → M → M → Prop} (ht : Def3 M T) {spec : M → M}

def code (spec : M → M) (r p : M) :=
  opairM (size p) (opairM (spec p) (opairM (mark hs he r p)
    (opairM (tag hs he hr p) (tag hs he ht p))))

theorem code_fn (h : DefFn1 M spec) (r : M) :
    DefFn1 M (code hs he hr ht spec r) :=
  hs.comp2 (h.comp2 ((mark_fn hs he r).comp2
    ((tag_def hs he hr).comp2 (tag_def hs he ht) defFn2_opairM)
    defFn2_opairM) defFn2_opairM) defFn2_opairM

theorem code_mem {p r L : M} (hp : size p ∈ₘ omegaM M) (fr : IsFiniteM r) (h : spec p ∈ₘ L) :
    code hs he hr ht spec r p ∈ₘ palette r L :=
  opairM_mem_prodM.mpr ⟨hp,opairM_mem_prodM.mpr ⟨h,opairM_mem_prodM.mpr
    ⟨mark_small hs he hp fr,opairM_mem_prodM.mpr
      ⟨tag_small hs he hr hp,tag_small hs he ht hp⟩⟩⟩⟩

def agrees (size enum : M → M) (p q : M) (R : M → M → M → Prop) :=
  ∀ x y z, x ∈ₘ size p → y ∈ₘ size p → z ∈ₘ size p →
    (R (enum p ⬝ₘ x) (enum p ⬝ₘ y) (enum p ⬝ₘ z) ↔
     R (enum q ⬝ₘ x) (enum q ⬝ₘ y) (enum q ⬝ₘ z))

theorem tag_agree {p q : M} (hp : size p ∈ₘ omegaM M) (eq : size p = size q)
    (e : tag hs he hr p = tag hs he hr q) : agrees size enum p q R := by
  intro x y z hx hy hz
  rw [← tag_read hs he hr hp hx hy hz,e]
  exact tag_read hs he hr (eq ▸ hp) (eq ▸ hx) (eq ▸ hy) (eq ▸ hz)

theorem code_eq {r p q : M} (hp : size p ∈ₘ omegaM M)
    (e : code hs he hr ht spec r p = code hs he hr ht spec r q) :
    size p = size q ∧ spec p = spec q ∧
    (∀ i, i ∈ₘ size p → (enum p ⬝ₘ i) ∈ₘ r → (enum q ⬝ₘ i) = (enum p ⬝ₘ i)) ∧
    agrees size enum p q R ∧ agrees size enum p q T := by
  obtain ⟨eq,e⟩ := opairM_inj e
  obtain ⟨es,e⟩ := opairM_inj e
  obtain ⟨em,e⟩ := opairM_inj e
  obtain ⟨a,b⟩ := opairM_inj e
  refine ⟨eq,es,?_,tag_agree hs he hr hp eq a,tag_agree hs he ht hp eq b⟩
  intro i hi hr
  have h := (mark_read hs he hp hr hi).mpr rfl
  rw [em] at h
  exact (mark_read hs he (eq ▸ hp) hr (eq ▸ hi)).mp h
#print axioms code_eq
end
end E949.Enc.Colors
