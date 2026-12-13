import IsoExtension
import NiceCCC
import NicePreserve

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal Erdos1127.Forcing
open scoped FirstOrder
namespace E949

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] [Countable M]
    {X : Type*} [AddCommGroup X] [Module ℚ X]

/-- The main forcing reduction. Every premise refers to the preparatory
model. The spectrum in the extension, its pairing property, preservation
of its cardinal, and transfer to the additive group of all reals are derived. -/
theorem negative_spectrum
    (wf : WellFounded (L_ZFC.Mem (M := M)))
    (A : Iso.Presentation M X) (ℙ : ForcingPoset M)
    {p₀ κ s Y : M} (hp₀ : p₀ ∈ₘ ℙ.P) (hs : IsFuncM s ℙ.P Y)
    (sub : ∀ p : M, p ∈ₘ ℙ.P → (s ⬝ₘ p) ⊆ₘ A.U)
    (mono : ∀ p : M, p ∈ₘ ℙ.P → ∀ q : M, q ∈ₘ ℙ.P → ple ℙ q p →
      ∀ x : M, x ∈ₘ (s ⬝ₘ p) → x ∈ₘ (s ⬝ₘ q))
    (free : ∀ p : M, p ∈ₘ ℙ.P → ∀ x : M, x ∈ₘ (s ⬝ₘ p) →
      ∀ y : M, y ∈ₘ (s ⬝ₘ p) → ¬ A.add x y ∈ₘ (s ⬝ₘ p))
    (pair : Pairing ℙ A.U s A.add)
    (ccc : IsKappaCCM ℙ (succCardM (omegaM M)))
    (card : IsInfCardinalM κ) (size : CardEqM A.U κ)
    (limit : ∀ μ : M, IsInfCardinalM μ → κ ≠ succCardM μ)
    (hp : CardLeM ℙ.P κ) (power : CardLeM (funsM (omegaM M) κ) κ)
    {rank : M → M → M} (defRank : DefFn2 M rank)
    (countable : ∀ x, x ∈ₘ κ → ∀ y, y ∈ₘ κ → x ≠ y →
      rank x y ∈ₘ succCardM (omegaM M))
    (strong : UnboundedRanks κ rank) :
    Consistent (insert sentence949.not ZFC) := by
  obtain ⟨G,_,hG⟩ := exists_generic_filter ℙ hp₀
  let F := realFieldM (ForcingExt ℙ hG)
  have cr := Nice.spectrum_continuum ℙ hG ccc card limit hp power defRank countable strong F
  have eq := cardEqM_trans (embed_eq_card ℙ hG size) (cardEqM_symm cr)
  obtain ⟨e,iso,law⟩ := Iso.identify_extension A ℙ hG wf F eq
  have preserve : IsCardinalM (embedG ℙ hG (cardM A.U)) := by
    rw [cardM_eq_iff.mpr size,cardM_eq_self card.1]
    have ground_eq := preparatory_continuum card limit power defRank countable strong
    exact Nice.preserve_cardinal ℙ hG ccc card (cardLeM_of_cardEqM (cardEqM_symm ground_eq))
  exact negative_of_pairing ℙ hG hs A.U A.add A.closed sub mono free A.definable
    pair preserve F e iso law

#print axioms negative_spectrum
end E949
