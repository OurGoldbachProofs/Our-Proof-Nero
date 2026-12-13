import DoubleHeight
import PrepSelect

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
structure Output (κ : M) (height b low : M → M) (rank : M → M → M)
    (cover : M → M → M → Prop) : Prop extends E949.Double.HeightSpec κ height b low where
  card : IsCardinalM κ
  unc : omegaM M ∈ₘ κ
  lim : ∀ μ, μ ∈ₘ κ → IsInfCardinalM μ → succCardM μ ∈ₘ κ
  power : CardLeM (funsM (omegaM M) κ) κ
  defRank : DefFn2 M rank
  defCover : Def3 M cover
  symm : ∀ x y, rank x y = rank y x
  symmCover : ∀ x y z, cover x y z → cover y x z
  countable : ∀ x, x ∈ₘ κ → ∀ y, y ∈ₘ κ → rank x y ∈ₘ succCardM (omegaM M)
  ge : ∀ x, x ∈ₘ κ → ∀ y, y ∈ₘ κ → height x ⊆ₘ rank x y
  count : ∀ a, a ∈ₘ κ → ∀ b, b ∈ₘ κ → a ≠ b →
    ∃ B, CardLeM B (omegaM M) ∧ ∀ z, z ∈ₘ κ → cover a b z → z ∈ₘ B
  strong : Strong κ (fun x y c => rank x y = c)
  late : Late κ (fun x y c => rank x y = c)
  leaf : Leaf κ height (fun x y c => rank x y = c) cover
end E949.Prep
