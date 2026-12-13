import EncColor
import LargeDeltaGroup
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Cohen Erdos1127.Constructible
open scoped FirstOrder
namespace E949.Enc.Colors
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
noncomputable section

theorem bij_def : Def3 M (IsBijM (M := M)) :=
  (Def3.of_formula (isBijF 0 1 2)).iff_of_equiv fun x y z => by
    rw [realize_isBijF_iff]; rfl

theorem choose_enum (P K : M) {supp : M → M} (hs : DefFn1 M supp)
    (fin : ∀ p, p ∈ₘ P → IsFiniteM (supp p)) (small : ∀ p, p ∈ₘ P → supp p ⊆ₘ K) :
    ∃ e : M → M, DefFn1 M e ∧ ∀ p, p ∈ₘ P → IsBijM (e p) (cardM (supp p)) (supp p) := by
  have d : Def2 M (fun p f => IsBijM f (cardM (supp p)) (supp p)) :=
    curry₂ (comp₃ bij_def defFn1_sndM ((defFn1_fstM.comp hs).comp defFn1_cardM)
      (defFn1_fstM.comp hs))
  obtain ⟨e,he,h⟩ := CH.select_internal P (powersetM (omegaM M ×ₘ K)) d (by
    intro p hp
    obtain ⟨f,hf⟩ := cardM_cardEq (supp p)
    refine ⟨f,mem_powersetM.mpr ?_,hf⟩
    intro t ht
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prodM.mp (hf.1.1.1 t ht)
    exact opairM_mem_prodM.mpr ⟨omegaM_isOrdinal.1 _ (isFiniteM_iff_cardM_mem_omegaM.mp
      (fin p hp)) _ hx,small _ hp _ hy⟩)
  exact ⟨e,he,fun p hp => (h p hp).2⟩

def matchAt (f x t : M) := opairM (f ⬝ₘ fstM t) (sndM t) ∈ₘ x
theorem match_def : Def3 M (matchAt (M := M)) := by
  apply curry₃
  exact comp₂ Def2.mem
    (((defFn1_fstM.comp defFn1_fstM).comp2 (defFn1_sndM.comp defFn1_fstM) defFn2_appM).comp2
      (defFn1_sndM.comp defFn1_sndM) defFn2_opairM) (defFn1_fstM.comp defFn1_sndM)

theorem match_one (f x : M) : Def1 M (matchAt f x) :=
  comp₃ match_def (DefFn1.const _) (DefFn1.const _) id_def

def pullVec (n f Q x : M) := sepM (n ×ₘ Q) (match_one f x)

theorem pullVec_iff (n f Q x t : M) : t ∈ₘ pullVec n f Q x ↔
    t ∈ₘ (n ×ₘ Q) ∧ matchAt f x t := mem_sepM _

theorem pullVec_pair {n f Q x i q : M} :
    opairM i q ∈ₘ pullVec n f Q x ↔
      (i ∈ₘ n ∧ q ∈ₘ Q) ∧ opairM (f ⬝ₘ i) q ∈ₘ x := by
  rw [pullVec_iff,opairM_mem_prodM]
  simp only [matchAt,fstM_opairM,sndM_opairM]

theorem pull_fn (n f Q : M) : DefFn1 M (pullVec n f Q) := by
  have d : Def2 M (matchAt f) := curry₂
    (comp₃ match_def (DefFn1.const _) defFn1_fstM defFn1_sndM)
  exact CH.fiber_def _ d

def pullSpec (n f Q S : M) := imageM S (pull_fn n f Q)

theorem pullSpec_iff {n f Q S v : M} :
    v ∈ₘ pullSpec n f Q S ↔ ∃ x : M, x ∈ₘ S ∧ pullVec n f Q x = v := mem_imageM _
#check defFn2_prodM
end
end E949.Enc.Colors
