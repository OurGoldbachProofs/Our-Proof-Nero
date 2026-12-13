import PrepLists
import EncDef

open FirstOrder FirstOrder.Language Erdos1127 E949.Enc
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder

namespace E949.Prep.Lists
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable (P Q : ForcingPoset M)
variable {G : Set M} (hG : IsGenericFilter (prodPoset P Q) G)

include hG in
theorem reflected (master : Master P Q) {R : M → M → Prop} (dr : Def2 M R)
    (mono : ∀ n p q, ple (prodPoset P Q) q p → R n p → R n q) :
    ∃ D, D ⊆ₘ (prodPoset P Q).P ∧ CardLeM D (omegaM M) ∧
      (∀ s, s ∈ₘ D → fstM s ∈ projLeftG G → s ∈ G) ∧
      ∀ n, n ∈ₘ omegaM M → (∃ p ∈ G, R n p) → ∃ s ∈ G, s ∈ₘ D ∧ R n s := by
  let T := prodPoset P Q
  let U := fun u => ∃ D, D ⊆ₘ T.P ∧ CardLeM D (omegaM M) ∧
    (∀ s, s ∈ₘ D → ple Q (sndM u) (sndM s)) ∧
    ∀ q, ple T q u → ∀ n, n ∈ₘ omegaM M → R n q → ∃ s, s ∈ₘ D ∧ R n s ∧ compat T q s
  have du : Def1 M U := by
    have x := defFn1_fstM (M := M)
    have y := defFn1_sndM (M := M)
    apply ex_def
    apply (Def1.comp_fn y (Def1.of_def2_right T.P def2_subM)).and
    apply (Def1.comp_fn y (Def1.of_def2_right (omegaM M) def2_cardLeM)).and
    apply Def1.and
    · apply all_def
      exact (comp₂ Def2.mem y (x.comp y)).imp (comp₂ (def2_ple Q) (x.comp (x.comp y)) (y.comp y))
    apply all_def
    apply (comp₂ (def2_ple T) y (x.comp x)).imp
    apply all_def
    apply (Def1.comp_fn y (Def1.mem_const (omegaM M))).imp
    apply (comp₂ dr y (x.comp y)).imp
    apply ex_def
    exact (comp₂ Def2.mem y (x.comp (x.comp (x.comp y)))).and
      ((comp₂ dr (x.comp y) y).and (comp₂ (def2_compat T) (x.comp (x.comp y)) y))
  have dense : IsDenseM T (sepM T.P du) := by
    refine ⟨sepM_sub du,fun p hp => ?_⟩
    obtain ⟨u,D,hu,hup,sub,small,right,meet⟩ := master R dr p hp
    exact ⟨u,(mem_sepM du).mpr ⟨hu,D,sub,small,right,fun q hq =>
      meet q (ple_mem_left T hq) hq⟩,hup⟩
  obtain ⟨u,hu,he⟩ := hG.generic _ dense
  obtain ⟨_,D,sub,small,right,meet⟩ := (mem_sepM du).mp he
  refine ⟨D,sub,small,?_,?_⟩
  · intro s hs hp
    have hle := right s hs
    obtain ⟨a,_,b,_,rfl⟩ := mem_prodM.mp (hG.sub_P _ hu)
    obtain ⟨p,_,q,hq,rfl⟩ := mem_prodM.mp (sub _ hs)
    rw [sndM_opairM,sndM_opairM] at hle
    rw [fstM_opairM] at hp
    exact (mem_prod_generic_iff hG).mpr ⟨hp,
      (isGenericFilter_projRightG hG).upward ⟨a,hu⟩ hq hle⟩
  · rintro n hn ⟨p,hp,hr⟩
    by_contra no
    have d := Def1.ex_of_def2 ((Def2.of_def1_right
      ((Def1.mem_const D).and (Def1.of_def2_left n dr))).and (def2_ple T))
    obtain ⟨w,hw,avoid⟩ := avoid_below T hG d (by
      rintro r hr' ⟨s,⟨hs,hrs⟩,hle⟩
      exact no ⟨s,hG.upward hr' (sub s hs) hle,hs,hrs⟩)
    obtain ⟨v,hv,hvu,hvp⟩ := hG.compat hu hp
    obtain ⟨q,hq,hqv,hqw⟩ := hG.compat hv hw
    obtain ⟨s,hs,hrs,r,_,hrq,hrs'⟩ := meet q (ple_trans T hqv hvu) n hn
      (mono n p q (ple_trans T hqv hvp) hr)
    exact avoid r (ple_trans T hrq hqw) ⟨s,⟨hs,hrs⟩,hrs'⟩

#print axioms reflected
end E949.Prep.Lists
