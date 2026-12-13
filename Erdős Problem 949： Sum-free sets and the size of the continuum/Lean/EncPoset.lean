import Erdos1127.Forcing.Names

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder

namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- Extension preserves the spectrum on the entire old coordinate space. -/
def ExtendsM (q p : M) : Prop :=
  fstM p ⊆ₘ fstM q ∧
    ∀ x : M, domM x ⊆ₘ fstM p → (x ∈ₘ sndM q ↔ x ∈ₘ sndM p)

private theorem post {f : M → M} {R : M → M → Prop} (hf : DefFn1 M f)
    (hr : Def2 M R) : Def2 M (fun x y => R x (f y)) := by
  exact (Def2.ex_of_def3 ((Def3.of_def2_12 hf).and
    (Def3.of_def2_02 hr))).iff_of_equiv fun x y => by simp

private theorem both {f g : M → M} {R : M → M → Prop} (hf : DefFn1 M f)
    (hg : DefFn1 M g) (hr : Def2 M R) : Def2 M (fun x y => R (f x) (g y)) :=
  post hg (post hf hr.swap).swap

theorem defExtendsM : Def2 M (ExtendsM (M := M)) := by
  have supp := both (defFn1_fstM (M := M)) defFn1_fstM def2_subM
  have inside := (both (defFn1_domM (M := M)) defFn1_fstM def2_subM).swap
  have spec := (post (defFn1_sndM (M := M)) Def2.mem).swap
  exact supp.swap.and (Def2.all_of_def3 ((Def3.of_def2_12 inside).imp
    ((Def3.of_def2_02 spec).iff (Def3.of_def2_12 spec))))

theorem ExtendsM.refl (p : M) : ExtendsM p p :=
  ⟨subM_refl _, fun _ _ => Iff.rfl⟩

theorem ExtendsM.trans {p q r : M} (h : ExtendsM p q) (k : ExtendsM q r) :
    ExtendsM p r :=
  ⟨subM_trans k.1 h.1, fun x hx =>
    (h.2 x (subM_trans hx k.1)).trans (k.2 x hx)⟩

private theorem defRelation : Def1 M (fun z : M => ExtendsM (fstM z) (sndM z)) := by
  have d := both (defFn1_fstM (M := M)) defFn1_sndM defExtendsM
  exact Definable.iff_of_equiv (fun xs => by simp)
    (Definable.reindex (g := (![0,0] : Fin 2 → Fin 1)) d)

noncomputable def extensionRelation (A : M) := sepM (A ×ₘ A) defRelation

theorem mem_extensionRelation {A q p : M} :
    opairM q p ∈ₘ extensionRelation A ↔ q ∈ₘ A ∧ p ∈ₘ A ∧ ExtendsM q p := by
  rw [extensionRelation,mem_sepM,opairM_mem_prodM,fstM_opairM,sndM_opairM,and_assoc]

/-- The spectral carrier need not be closed under arbitrary changes of coordinates. -/
structure Family (A V : M) : Prop where
  top : opairM (emptyM M) (emptyM M) ∈ₘ A
  sub : ∀ p : M, p ∈ₘ A → sndM p ⊆ₘ V
  carry : ∀ p : M, p ∈ₘ A → ∀ x : M, x ∈ₘ sndM p → domM x ⊆ₘ fstM p
  nonzero : ∀ p : M, p ∈ₘ A → ∀ x : M, x ∈ₘ sndM p → ¬ domM x ⊆ₘ emptyM M

noncomputable def spectrumMap (A : M) := mkFuncM A defFn1_sndM

namespace Family
variable {A V : M} (F : Family A V)

noncomputable def poset : ForcingPoset M where
  P := A
  le := extensionRelation A
  one := opairM (emptyM M) (emptyM M)
  one_mem := F.top
  le_sub := sepM_sub defRelation
  refl p hp := mem_extensionRelation.mpr ⟨hp,hp,ExtendsM.refl p⟩
  trans p q r hp hq := by
    obtain ⟨h₁,_,h₂⟩ := mem_extensionRelation.mp hp
    obtain ⟨_,h₃,h₄⟩ := mem_extensionRelation.mp hq
    exact mem_extensionRelation.mpr ⟨h₁,h₃,h₂.trans h₄⟩
  le_one p hp := by
    refine mem_extensionRelation.mpr ⟨hp,F.top,?_⟩
    rw [ExtendsM,fstM_opairM,sndM_opairM]
    exact ⟨fun x hx => (notMem_emptyM x hx).elim, fun x hx =>
      ⟨fun h => (F.nonzero p hp x h hx).elim,fun h => (notMem_emptyM x h).elim⟩⟩

theorem ple_iff {q p : M} (hq : q ∈ₘ F.poset.P) (hp : p ∈ₘ F.poset.P) :
    ple F.poset q p ↔ ExtendsM q p :=
  ⟨fun h => (mem_extensionRelation.mp h).2.2,fun h => mem_extensionRelation.mpr ⟨hq,hp,h⟩⟩

theorem spectrum_func : IsFuncM (spectrumMap A) F.poset.P (powersetM V) :=
  isFuncM_mkFuncM defFn1_sndM (fun p hp => mem_powersetM.mpr (F.sub p hp))

theorem read_spectrum {p : M} (hp : p ∈ₘ F.poset.P) :
    (spectrumMap A ⬝ₘ p) = sndM p :=
  appM_mkFuncM (Y := powersetM V) defFn1_sndM (fun q hq =>
    mem_powersetM.mpr (F.sub q hq)) hp

theorem spectrum_sub (p : M) (hp : p ∈ₘ F.poset.P) : (spectrumMap A ⬝ₘ p) ⊆ₘ V := by
  rw [F.read_spectrum hp]; exact F.sub p hp

theorem spectrum_mono (p : M) (hp : p ∈ₘ F.poset.P) (q : M) (hq : q ∈ₘ F.poset.P)
    (hqp : ple F.poset q p) : ∀ x : M, x ∈ₘ (spectrumMap A ⬝ₘ p) →
      x ∈ₘ (spectrumMap A ⬝ₘ q) := by
  rw [F.read_spectrum hp,F.read_spectrum hq]
  intro x hx
  exact (((F.ple_iff hq hp).mp hqp).2 x (F.carry p hp x hx)).mpr hx

#print axioms spectrum_mono
#print axioms poset
end Family
end E949.Enc
