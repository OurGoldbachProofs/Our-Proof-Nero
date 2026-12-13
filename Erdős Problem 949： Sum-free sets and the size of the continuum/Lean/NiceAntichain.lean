import CHSelect
import Erdos1127.Forcing.Cardinals
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Nice
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem maximal (ℙ : ForcingPoset M) (C : M) (sub : C ⊆ₘ ℙ.P) :
    ∃ A, A ⊆ₘ C ∧ IsAntichainM ℙ A ∧
      ∀ p, p ∈ₘ C → ∃ q, q ∈ₘ A ∧ compat ℙ p q := by
  obtain ⟨A,ha,independent,blocked⟩ :=
    CH.greedy_internal C (fun p q => p ≠ q ∧ compat ℙ p q)
      (Def2.eq.not.and (def2_compat ℙ))
      (fun _ _ _ _ h => ⟨Ne.symm h.1,compat_symm ℙ h.2⟩)
      (fun _ _ h => h.1 rfl)
  refine ⟨A,ha,⟨subM_trans ha sub,?_⟩,?_⟩
  · intro p q hp hq ne cp
    exact independent p hp q hq ⟨ne,cp⟩
  · intro p hp
    by_cases h : p ∈ₘ A
    · have hP := sub p hp
      exact ⟨p,h,p,hP,ple_refl ℙ hP,ple_refl ℙ hP⟩
    obtain ⟨q,hq,_,cp⟩ := blocked p hp h
    exact ⟨q,hq,cp⟩

theorem meets (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)
    {A C p : M}
    (cover : ∀ p, p ∈ₘ C → ∃ q, q ∈ₘ A ∧ compat ℙ p q)
    (down : ∀ q r, q ∈ₘ C → ple ℙ r q → r ∈ₘ C)
    (hp : p ∈ G) (hc : p ∈ₘ C) : ∃ q, q ∈ G ∧ q ∈ₘ A := by
  have defn : Def1 M (fun r => ∃ q, q ∈ₘ A ∧ ple ℙ r q) :=
    Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const A)).and (def2_ple ℙ))
  have dense : IsDenseBelowM ℙ (sepM ℙ.P defn) p := by
    refine ⟨sepM_sub defn,?_⟩
    intro r _ hrp
    obtain ⟨q,hq,s,hs,hsr,hsq⟩ := cover r (down p r hc hrp)
    exact ⟨s,(mem_sepM defn).mpr ⟨hs,q,hq,hsq⟩,hsr⟩
  obtain ⟨s,hs,hd,_⟩ := IsGenericFilter.meets_denseBelow ℙ hG hp dense
  obtain ⟨q,hq,hsq⟩ := ((mem_sepM defn).mp hd).2
  exact ⟨q,hG.upward hs (ple_mem_right ℙ hsq) hsq,hq⟩

/-- An internal, definable sequence of antichains, one per entry of C. -/
theorem family (ℙ : ForcingPoset M) {C : M → M} (hC : DefFn1 M C)
    (sub : ∀ n, n ∈ₘ omegaM M → C n ⊆ₘ ℙ.P) :
    ∃ A : M → M, DefFn1 M A ∧ ∀ n, n ∈ₘ omegaM M →
      A n ⊆ₘ C n ∧ IsAntichainM ℙ (A n) ∧
      ∀ p, p ∈ₘ C n → ∃ q, q ∈ₘ A n ∧ compat ℙ p q := by
  have ind : Def1 M (fun B => ∀ p, p ∈ₘ B → ∀ q, q ∈ₘ B →
      ¬ (p ≠ q ∧ compat ℙ p q)) :=
    Def1.all_of_def2 (Def2.mem.swap.imp (Def2.all_of_def3
      ((Def3.of_def2_02 Def2.mem.swap).imp
        (Def3.of_def2_12 (Def2.eq.not.and (def2_compat ℙ)).not))))
  have hit : Def2 M (fun B p => ∃ q, q ∈ₘ B ∧ compat ℙ p q) :=
    Def2.ex_of_def3 ((Def3.of_def2_02 Def2.mem.swap).and (Def3.of_def2_12 (def2_compat ℙ)))
  have defn : Def2 M (fun n B => (∀ p, p ∈ₘ B → p ∈ₘ C n) ∧
      (∀ p, p ∈ₘ B → ∀ q, q ∈ₘ B → ¬ (p ≠ q ∧ compat ℙ p q)) ∧
      ∀ p, p ∈ₘ C n → ∃ q, q ∈ₘ B ∧ compat ℙ p q) :=
    (Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).imp
      (Def3.of_def2_02 (CH.family_mem_def hC)))).and
      ((Def2.of_def1_right ind).and (Def2.all_of_def3
        ((Def3.of_def2_02 (CH.family_mem_def hC)).imp (Def3.of_def2_12 hit))))
  have total : ∀ n, n ∈ₘ omegaM M → ∃ B, B ∈ₘ powersetM ℙ.P ∧
      (∀ p, p ∈ₘ B → p ∈ₘ C n) ∧
      (∀ p, p ∈ₘ B → ∀ q, q ∈ₘ B → ¬ (p ≠ q ∧ compat ℙ p q)) ∧
      ∀ p, p ∈ₘ C n → ∃ q, q ∈ₘ B ∧ compat ℙ p q := by
    intro n hn
    obtain ⟨B,hb,anti,cover⟩ := maximal ℙ (C n) (sub n hn)
    exact ⟨B,mem_powersetM.mpr anti.1,hb,
      fun p hp q hq h => anti.2 p q hp hq h.1 h.2,cover⟩
  obtain ⟨A,ha,spec⟩ := CH.select_internal _ _ defn total
  refine ⟨A,ha,?_⟩
  intro n hn
  obtain ⟨inP,small,anti,cover⟩ := spec n hn
  exact ⟨small,⟨mem_powersetM.mp inP,fun p q hp hq ne cp =>
    anti p hp q hq ⟨ne,cp⟩⟩,cover⟩

#print axioms family

#print axioms maximal
#print axioms meets
end E949.Nice
