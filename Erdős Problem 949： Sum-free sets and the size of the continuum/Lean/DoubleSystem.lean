import LargeDeltaGroup
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- A two-level family of candidates in a ground model. The candidate
index x is itself the graph of a finitely supported vector. -/
structure System (κ E I R : M) (size group root top branch : M → M)
    (mark : M → M → M) (height closed : M → M)
    (coarse : M → M → M → M) (fine : M → M → M) : Prop where
  defSize : DefFn1 M size
  defGroup : DefFn1 M group
  defRoot : DefFn1 M root
  defTop : DefFn1 M top
  defBranch : DefFn1 M branch
  defMark : DefFn2 M mark
  defHeight : DefFn1 M height
  defClosed : DefFn1 M closed
  defFine : DefFn2 M fine
  defCoarse : DefFn2 M (coarse R)
  indices : I ⊆ₘ succCardM (omegaM M)
  many : CardEqM I (succCardM (omegaM M))
  finite : IsFiniteM R
  reg : ∀ i, i ∈ₘ I → IsRegularCardM (size i)
  large : ∀ i, i ∈ₘ I → succCardM (omegaM M) ∈ₘ size i
  below : ∀ i, i ∈ₘ I → size i ∈ₘ κ
  sub : ∀ i, i ∈ₘ I → group i ⊆ₘ E
  card : ∀ i, i ∈ₘ I → CardEqM (group i) (size i)
  finiteRoot : ∀ i, i ∈ₘ I → IsFiniteM (root i)
  rootSub : ∀ i, i ∈ₘ I → R ⊆ₘ root i
  rootDelta : ∀ i j, i ∈ₘ I → j ∈ₘ I → i ≠ j → root i ∩ₘ root j = R
  rootAvoid : ∀ i, i ∈ₘ I → (root i ∩ₘ closed R) ⊆ₘ R
  topCountable : ∀ i, i ∈ₘ I → top i ∈ₘ succCardM (omegaM M)
  spaced : ∀ i j, i ∈ₘ I → j ∈ₘ I → i ∈ₘ j → top i ∈ₘ j
  branchFinite : ∀ i, i ∈ₘ I → ∀ x, x ∈ₘ group i → IsFiniteM (branch x)
  branchSub : ∀ i, i ∈ₘ I → ∀ x, x ∈ₘ group i → branch x ⊆ₘ κ
  inBranch : ∀ i, i ∈ₘ I → ∀ x, x ∈ₘ group i → root i ⊆ₘ branch x
  delta : ∀ i, i ∈ₘ I → ∀ x y, x ∈ₘ group i → y ∈ₘ group i → x ≠ y →
    branch x ∩ₘ branch y = root i
  marked : ∀ i, i ∈ₘ I → ∀ x, x ∈ₘ group i → mark (root i) x ∈ₘ (branch x \ₘ root i)
  nonzero : ∀ i, i ∈ₘ I → ∀ x, x ∈ₘ group i → ∃ q, opairM (mark (root i) x) q ∈ₘ x
  high : ∀ i, i ∈ₘ I → ∀ x, x ∈ₘ group i → ∀ a, a ∈ₘ (branch x \ₘ root i) → i ∈ₘ height a
  bounded : ∀ i, i ∈ₘ I → ∀ x, x ∈ₘ group i → ∀ a, a ∈ₘ branch x → height a ⊆ₘ top i
  avoids : ∀ i, i ∈ₘ I → ∀ x, x ∈ₘ group i → (branch x ∩ₘ closed (root i)) ⊆ₘ root i
  avoidsCommon : ∀ i, i ∈ₘ I → ∀ x, x ∈ₘ group i → (branch x ∩ₘ closed R) ⊆ₘ R
  clean : ∀ i j, i ∈ₘ I → j ∈ₘ I → ∀ x, x ∈ₘ group i → ∀ a, a ∈ₘ (branch x \ₘ root i) → ¬ a ∈ₘ root j
  cross : ∀ i j, i ∈ₘ I → j ∈ₘ I → i ≠ j → ∀ x, x ∈ₘ group i → ∀ y, y ∈ₘ group j →
    branch x ∩ₘ branch y = R
  sameFine : ∀ i, i ∈ₘ I → ∀ x y, x ∈ₘ group i → y ∈ₘ group i →
    fine (root i) x = fine (root i) y
  sameCoarse : ∀ i j, i ∈ₘ I → j ∈ₘ I → ∀ x, x ∈ₘ group i → ∀ y, y ∈ₘ group j →
    coarse R (root i) x = coarse R (root j) y

end E949.Double
