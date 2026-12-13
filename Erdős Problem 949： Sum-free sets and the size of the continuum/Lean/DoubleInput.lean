import DoubleSystem
import LargeDeltaVector
import LargeDeltaForbidden
import CHStage

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- Input to the two-level thinning. All indexing maps and sets are
internal, including the exact and the order-type colours. -/
structure Input (κ E : M) (branch : M → M) (mark : M → M → M)
    (height closed : M → M) (coarse : M → M → M → M) (fine : M → M → M)
    (Q : M) (b low maximum exactPalette typePalette : M → M) : Prop where
  card : IsCardinalM κ
  unc : omegaM M ∈ₘ κ
  lim : ∀ μ, μ ∈ₘ κ → IsInfCardinalM μ → succCardM μ ∈ₘ κ
  hE : CardLeM κ E
  defBranch : DefFn1 M branch
  defMark : DefFn2 M mark
  defHeight : DefFn1 M height
  defClosed : DefFn1 M closed
  defFine : DefFn2 M fine
  defCoarse : ∀ R, IsFiniteM R → DefFn2 M (coarse R)
  defB : DefFn1 M b
  defLow : DefFn1 M low
  defMax : DefFn1 M maximum
  hB : ∀ i, i ∈ₘ succCardM (omegaM M) → b i ∈ₘ κ
  tail : ∀ χ, χ ∈ₘ κ → ∃ m, m ∈ₘ succCardM (omegaM M) ∧
    ∀ i, i ∈ₘ succCardM (omegaM M) → m ∈ₘ i → χ ⊆ₘ b i
  small : ∀ i, i ∈ₘ succCardM (omegaM M) → ¬ CardLeM κ (low i)
  high : ∀ i, i ∈ₘ succCardM (omegaM M) → ∀ a, a ∈ₘ κ → ¬ a ∈ₘ low i → i ∈ₘ height a
  cc : ∀ r, IsFiniteM r → CardLeM (closed r) (omegaM M)
  mono : ∀ r t, r ⊆ₘ t → closed r ⊆ₘ closed t
  count : CardLeM Q (omegaM M)
  finite : ∀ x, x ∈ₘ E → IsFiniteM (branch x)
  bounded : ∀ x, x ∈ₘ E → branch x ⊆ₘ κ
  graph : ∀ x, x ∈ₘ E → x ∈ₘ finSubM (branch x ×ₘ Q)
  markSpec : ∀ r x, x ∈ₘ E → r ⊆ₘ branch x →
    (∃ j q, j ∈ₘ branch x ∧ ¬ j ∈ₘ r ∧ q ∈ₘ Q ∧ opairM j q ∈ₘ x) →
    mark r x ∈ₘ (branch x \ₘ r) ∧ ∃ q, opairM (mark r x) q ∈ₘ x
  maxOrd : ∀ x, x ∈ₘ E → maximum x ∈ₘ succCardM (omegaM M)
  maxLe : ∀ x, x ∈ₘ E → ∀ a, a ∈ₘ branch x → height a ⊆ₘ maximum x
  exactBound : ∀ r, IsFiniteM r → CardLeM (exactPalette r) (succCardM (omegaM M))
  exactMap : ∀ r, IsFiniteM r → ∀ x, x ∈ₘ E → r ⊆ₘ branch x →
    mark r x ∈ₘ (branch x \ₘ r) → fine r x ∈ₘ exactPalette r
  typeBound : ∀ R, IsFiniteM R → CardLeM (typePalette R) (omegaM M)
  typeMap : ∀ R r x, IsFiniteM R → x ∈ₘ E → R ⊆ₘ r → r ⊆ₘ branch x →
    mark r x ∈ₘ (branch x \ₘ r) → coarse R r x ∈ₘ typePalette R
  same : ∀ r x y, x ∈ₘ E → y ∈ₘ E → r ⊆ₘ branch x → r ⊆ₘ branch y →
    mark r x ∈ₘ (branch x \ₘ r) → mark r y ∈ₘ (branch y \ₘ r) →
    fine r x = fine r y → maximum x = maximum y ∧
      ∀ R, R ⊆ₘ r → coarse R r x = coarse R r y

end E949.Double

