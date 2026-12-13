import CrossGroups
import DoubleLate
import DoubleSystem
import PrepSelect
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
  {κ E I R : M} {size group root top branch : M → M}
  {mark : M → M → M} {height closed : M → M}
  {coarse : M → M → M → M} {fine : M → M → M}
  (sys : System κ E I R size group root top branch mark height closed coarse fine)
  {rank : M → M → M}

include sys in
theorem filtered (heightOrd : ∀ u, u ∈ₘ κ → IsOrdinalM (height u))
    (hr : DefFn2 M rank) (rankOrd : ∀ x, x ∈ₘ κ → ∀ y, y ∈ₘ κ → IsOrdinalM (rank x y)) (sym : ∀ a b, rank a b = rank b a)
    (strong : Prep.Strong κ (fun x y c => rank x y = c))
    {cover : M → M → M → Prop} {d m k : M}
    (hd : d ∈ₘ succCardM (omegaM M)) (hk : IsRegularCardM k)
    (L : LeafAt κ R height rank cover m k)
    (sufficient : ∀ i, i ∈ₘ I → m ∈ₘ i ∧ k ∈ₘ size i)
    (late : Prep.Late κ (fun a b c => rank a b = c)) :
    ∃ i j x y, i ∈ₘ I ∧ j ∈ₘ I ∧ i ∈ₘ j ∧ x ∈ₘ group i ∧ y ∈ₘ group j ∧
      hitsRoot root branch R d rank i y ∧
      (∀ b, b ∈ₘ (branch y \ₘ R) → top j ⊆ₘ rank (mark (root i) x) b) ∧
      (∀ z, z ∈ₘ R → cover (mark (root i) x) (mark (root j) y) z) ∧
      (∀ a, a ∈ₘ (branch x \ₘ root i) → ∀ b, b ∈ₘ (branch y \ₘ root j) →
        top j ∈ₘ rank a b) := by
  exact screen_pair sys heightOrd hr rankOrd sym strong hd hk L sufficient (sys.late hr late)
#print axioms filtered
end E949.Double
