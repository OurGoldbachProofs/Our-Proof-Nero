import DeltaCross
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem cc_from_matrix (ℙ : ForcingPoset M)  (reg : IsRegularCardM (succCardM (omegaM M)))
    (unc : omegaM M ∈ₘ (succCardM (omegaM M))) {supp : M → M} (hs : DefFn1 M supp)
    (R : M) (bounded : ∀ p, p ∈ₘ ℙ.P → supp p ⊆ₘ R)
    (fin : ∀ p, p ∈ₘ ℙ.P → IsFiniteM (supp p))
    (forbidden palette : M → M) (color : M → M → M)
    (sf : ∀ r, IsFiniteM r → ¬ CardLeM (succCardM (omegaM M)) (forbidden r))
    (sp : ∀ r, IsFiniteM r → ¬ CardLeM (succCardM (omegaM M)) (palette r))
    (hc : ∀ r, IsFiniteM r → DefFn1 M (color r))
    (maps : ∀ r, IsFiniteM r → ∀ p, p ∈ₘ ℙ.P → r ⊆ₘ supp p →
      (supp p ∩ₘ forbidden r) ⊆ₘ r → color r p ∈ₘ palette r)
    (colour : M → M → M → Prop) (strong : Prep.Strong R colour)
    (d : M → M) (hd : ∀ r, IsFiniteM r → d r ∈ₘ succCardM (omegaM M))
    (merge : ∀ p q, p ∈ₘ ℙ.P → q ∈ₘ ℙ.P → ∀ r, (supp p ∩ₘ supp q) = r →
      (supp p ∩ₘ forbidden r) ⊆ₘ r → (supp q ∩ₘ forbidden r) ⊆ₘ r →
      color r p = color r q → CrossAbove colour (d r) r (supp p) (supp q) →
        Forcing.compat ℙ p q) : IsKappaCCM ℙ (succCardM (omegaM M)) := by
  exact cc_from_thinning ℙ reg unc hs R bounded fin forbidden palette color sf sp hc maps
    (fun r => CrossAbove colour (d r) r)
    (fun r hr J => delta_cross strong (hd r hr) r J) merge
#print axioms cc_from_matrix
end E949
