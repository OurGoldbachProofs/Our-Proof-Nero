import PrepShapeBound
import PrepEnum
import PrepMasterOrder
import PrepTowerPower
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.PrepTower
open scoped FirstOrder
namespace E949.Prep
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
theorem coded_cc (P C : M) {top : M → M} (ht : DefFn1 M top)
    {shape : M → M → M} (ds : DefFn2 M shape)
    (palette : CardLeM C (powersetM (omegaM M)))
    (count : ∀ p, p ∈ₘ P → CardLeM (top p) (omegaM M))
    (mem : ∀ p, p ∈ₘ P → ∀ e, IsInjM e (top p) (omegaM M) → shape p e ∈ₘ C)
    (merge : ∀ p q, p ∈ₘ P → q ∈ₘ P → ∀ e f, IsInjM e (top p) (omegaM M) →
      IsInjM f (top q) (omegaM M) → shape p e = shape q f →
      (∀ x, x ∈ₘ top p → x ∈ₘ top q → (e ⬝ₘ x) = (f ⬝ₘ x)) →
      Forcing.compat (Code.appendTop P) p q) (g : M) :
    IsKappaCCM (Code.appendTop P) (μ g) := by
  refine ⟨(mu_reg _).1,?_⟩
  intro A anti
  have hw : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal,subM_refl _⟩
  let K := cardM (powersetM (omegaM M))
  have hk : IsCardinalM K := cardM_isCardinal _
  have wo := cardM_lt_iff.mpr (Constructible.cantor_cardLtM (omegaM M))
  rw [cardM_eq_self omegaM_isCardinal] at wo
  have ki : IsInfCardinalM K := ⟨hk,hk.1.1 _ wo⟩
  have b : CardLeM A K := by
    by_cases h : emptyM M ∈ₘ A
    · apply cardLeM_trans _ (cardLeM_trans (CH.countable_singleton (emptyM M)) (cardLeM_of_subM ki.2))
      apply cardLeM_of_subM
      intro p hp
      have eq : p = emptyM M := by
        by_contra ne
        exact anti.2 p _ hp h ne ⟨p,anti.1 _ hp,ple_refl _ (anti.1 _ hp),ple_one _ (anti.1 _ hp)⟩
      exact mem_pairM.mpr (Or.inl eq)
    have sub : A ⊆ₘ P := by
      intro p hp
      rcases mem_insertM.mp (show p ∈ₘ insertM (emptyM M) P from anti.1 _ hp) with rfl|k
      · exact (h hp).elim
      exact k
    by_cases ne : ∃ p, p ∈ₘ A
    · obtain ⟨e,he,inj⟩ := enumerate (A := A) ht (fun p hp => count _ (sub p hp))
      apply shape_bound ki (cardLeM_of_subM (succ_sub omegaM_isCardinal hk wo))
        (funs_power hw) (cardLeM_trans palette (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _))))
        ne (DefFn1.comp2 (show DefFn1 M (fun x => x) from Def2.eq) he ds) he ht
        (fun p hp => mem _ (sub p hp) _ (inj p hp)) (fun p hp => count _ (sub p hp))
        (fun p hp => (inj p hp).1)
      intro p q hp hq eq same
      by_contra neq
      exact anti.2 p q hp hq neq (merge p q (sub p hp) (sub q hq) _ _ (inj p hp) (inj q hq) eq same)
    exact cardLeM_of_subM (fun p hp => (ne ⟨p,hp⟩).elim)
  have le := cardM_le_iff.mpr (power_mono (cardLeM_of_subM ((thetaCard g).1.1 _ (omega_lt_theta g))))
  have lt : K ∈ₘ μ g := by
    rcases (ord_sub_iff hk.1 (cardM_isCardinal (powersetM (θ g))).1).mp le with h|h
    · exact (muCard g).1.1 _ (succCardM_spec (cardM_isCardinal _)).2.2.1 _ h
    · rw [show K = _ from h]; exact (succCardM_spec (cardM_isCardinal _)).2.2.1
  exact ⟨cardLeM_trans b (cardLeM_of_subM ((muCard g).1.1 _ lt)),
    fun e => not_cardLeM_of_ord_lt (muCard g) lt (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm e)) b)⟩
#print axioms coded_cc
end E949.Prep

