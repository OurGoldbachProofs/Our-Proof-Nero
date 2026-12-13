import NiceAntichain
import NiceFamily
import NiceReal
import NiceLower
import CHSuccessor
import Continuum949
import Erdos1127.Internal.Reals

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing Erdos1127.Internal
open scoped FirstOrder

namespace E949.Nice
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)

theorem ccc_lists (ccc : IsKappaCCM ℙ (succCardM (omegaM M))) : HasLists ℙ hG := by
  intro B _
  obtain ⟨τ,rfl⟩ := Quotient.exists_rep B
  let C := fun n => sepM ℙ.P (Def1.of_def2_left n (forces_bit_def ℙ τ.val))
  have hd : DefFn1 M C := CH.fiber_def _ (forces_bit_def ℙ τ.val)
  have mem : ∀ n p, p ∈ₘ C n ↔ p ∈ₘ ℙ.P ∧ ForcesMem ℙ p (checkM ℙ n) τ.val :=
    fun n _ => mem_sepM (Def1.of_def2_left n (forces_bit_def ℙ τ.val))
  obtain ⟨A,ha,choose⟩ := family ℙ hd (fun _ _ => sepM_sub _)
  have count : ∀ n, n ∈ₘ omegaM M → A n ⊆ₘ ℙ.P ∧ CardLeM (A n) (omegaM M) := by
    intro n hn
    have ant := (choose n hn).2.1
    have lt := cardM_lt_iff.mpr (ccc.2 _ ant)
    rw [cardM_eq_self ccc.1.1] at lt
    exact ⟨ant.1,cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _)))
      (CHStage.smaller_than_succ omegaM_isCardinal lt)⟩
  obtain ⟨K,sub,small,spec⟩ := assemble ℙ ha count
  refine ⟨K,sub,small,?_⟩
  intro n hn
  change embedG ℙ hG n ∈ₘ mkExt ℙ hG τ ↔ _
  rw [embedG,mkExt_mem_iff]
  constructor
  · rintro ⟨p,hp,h⟩
    have down : ∀ q r, q ∈ₘ C n → ple ℙ r q → r ∈ₘ C n := by
      intro q r hq le
      have force := forcesMem_le ℙ le ((mem n q).mp hq).2
      exact (mem n r).mpr ⟨force.1,force⟩
    obtain ⟨q,hq,hqa⟩ := meets ℙ hG (choose n hn).2.2 down hp ((mem n p).mpr ⟨h.1,h⟩)
    exact ⟨q,hq,(spec n hn q).mpr hqa⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨p,hp,((mem n p).mp ((choose n hn).1 p ((spec n hn p).mp h))).2⟩

theorem ccc_continuum (ccc : IsKappaCCM ℙ (succCardM (omegaM M))) {κ : M}
    (card : IsInfCardinalM κ) (lower : CardLeM κ (powersetM (omegaM M)))
    (hp : CardLeM ℙ.P κ) (power : CardLeM (funsM (omegaM M) κ) κ) :
    CardEqM (powersetM (omegaM (ForcingExt ℙ hG))) (embedG ℙ hG κ) :=
  continuum_eq ℙ hG card lower hp power (cover_of_lists ℙ hG (ccc_lists ℙ hG ccc))

theorem spectrum_continuum (ccc : IsKappaCCM ℙ (succCardM (omegaM M))) {κ : M}
    (card : IsInfCardinalM κ)
    (limit : ∀ μ : M, IsInfCardinalM μ → κ ≠ succCardM μ)
    (hp : CardLeM ℙ.P κ) (power : CardLeM (funsM (omegaM M) κ) κ)
    {rank : M → M → M} (defRank : DefFn2 M rank)
    (countable : ∀ x, x ∈ₘ κ → ∀ y, y ∈ₘ κ → x ≠ y →
      rank x y ∈ₘ succCardM (omegaM M))
    (strong : UnboundedRanks κ rank)
    (F : CompleteOrderedFieldM (ForcingExt ℙ hG)) :
    CardEqM F.R (embedG ℙ hG κ) := by
  have eq := preparatory_continuum card limit power defRank countable strong
  exact cardEqM_trans (cardEqM_R_powerset_omega F)
    (ccc_continuum ℙ hG ccc card (cardLeM_of_cardEqM eq) hp power)

#print axioms ccc_lists
#print axioms ccc_continuum
#print axioms spectrum_continuum
end E949.Nice
