import GenericTransfer949
import Pairing949

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal Erdos1127.Forcing
open scoped FirstOrder
namespace E949
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)

/-- The ground-model pairing property suffices for all internal sets of the
extension, including sets not embedded from the ground model. -/
theorem negative_of_pairing
    {s Y : M} (hs : IsFuncM s ℙ.P Y) (V : M) (add : M → M → M)
    (closed : ∀ x, x ∈ₘ V → ∀ y, y ∈ₘ V → add x y ∈ₘ V)
    (sub : ∀ p : M, p ∈ₘ ℙ.P → (s ⬝ₘ p) ⊆ₘ V)
    (mono : ∀ p : M, p ∈ₘ ℙ.P → ∀ q : M, q ∈ₘ ℙ.P → ple ℙ q p →
      ∀ x : M, x ∈ₘ (s ⬝ₘ p) → x ∈ₘ (s ⬝ₘ q))
    (free : ∀ p : M, p ∈ₘ ℙ.P → ∀ x : M, x ∈ₘ (s ⬝ₘ p) →
      ∀ y : M, y ∈ₘ (s ⬝ₘ p) → ¬ add x y ∈ₘ (s ⬝ₘ p))
    (ha : DefFn2 M add) (pair : Pairing ℙ V s add)
    (preserve : IsCardinalM (embedG ℙ hG (cardM V)))
    (F : CompleteOrderedFieldM (ForcingExt ℙ hG)) (e : ForcingExt ℙ hG)
    (iso : IsBijM e (embedG ℙ hG V) F.R)
    (map_add : ∀ x, x ∈ₘ V → ∀ y, y ∈ₘ V →
      (e ⬝ₘ embedG ℙ hG (add x y)) =
        (F.add ⬝ₘ opairM (e ⬝ₘ embedG ℙ hG x) (e ⬝ₘ embedG ℙ hG y)))
    : Consistent (insert sentence949.not ZFC) := by
  apply negative_of_generic_vector ℙ hG hs V add closed sub mono free F e iso map_add
  intro A
  refine Quotient.inductionOn A fun τ => ?_
  intro hA eq dis
  obtain ⟨x,y,_,_,hx,hy,hxy⟩ := force_hit ℙ hG hs preserve ha pair τ hA eq dis
  exact ⟨x,y,hx,hy,hxy⟩

/-- Choose a generic filter through a prescribed condition. Only the
chain-condition threshold is required to be regular. -/
theorem negative_of_cc_pairing [Countable M] {p₀ κ : M} (hp : p₀ ∈ₘ ℙ.P)
    {s Y : M} (hs : IsFuncM s ℙ.P Y) (V : M) (add : M → M → M)
    (closed : ∀ x, x ∈ₘ V → ∀ y, y ∈ₘ V → add x y ∈ₘ V)
    (sub : ∀ p : M, p ∈ₘ ℙ.P → (s ⬝ₘ p) ⊆ₘ V)
    (mono : ∀ p : M, p ∈ₘ ℙ.P → ∀ q : M, q ∈ₘ ℙ.P → ple ℙ q p →
      ∀ x : M, x ∈ₘ (s ⬝ₘ p) → x ∈ₘ (s ⬝ₘ q))
    (free : ∀ p : M, p ∈ₘ ℙ.P → ∀ x : M, x ∈ₘ (s ⬝ₘ p) →
      ∀ y : M, y ∈ₘ (s ⬝ₘ p) → ¬ add x y ∈ₘ (s ⬝ₘ p))
    (ha : DefFn2 M add) (pair : Pairing ℙ V s add)
    (cc : IsKappaCCM ℙ κ) (reg : IsRegularCardM κ) (bound : κ ⊆ₘ cardM V)
    (identify : ∀ G : Set M, p₀ ∈ G → ∀ hG : IsGenericFilter ℙ G,
      ∃ (F : CompleteOrderedFieldM (ForcingExt ℙ hG)) (e : ForcingExt ℙ hG),
        IsBijM e (embedG ℙ hG V) F.R ∧
        ∀ x, x ∈ₘ V → ∀ y, y ∈ₘ V →
          (e ⬝ₘ embedG ℙ hG (add x y)) =
            (F.add ⬝ₘ opairM (e ⬝ₘ embedG ℙ hG x) (e ⬝ₘ embedG ℙ hG y))) :
    Consistent (insert sentence949.not ZFC) := by
  obtain ⟨H,hh,hH⟩ := exists_generic_filter ℙ hp
  obtain ⟨F,e,iso,law⟩ := identify H hh hH
  have preserved := kappaCC_preserves_cardinals_ge ℙ hH cc reg (cardM_isCardinal V) bound
  exact negative_of_pairing ℙ hH hs V add closed sub mono free ha pair preserved F e iso law

#print axioms negative_of_pairing
#print axioms negative_of_cc_pairing
end E949
