import Q473Plus.Effect.MITChart
import Q473Plus.Effect.RationalBranches
import Q473Plus.Effect.FieldRank
namespace Q473Plus.Effect.Atlas
open UniformBombieriLang.BirationalTypes UniformBombieriLang.UniformPoints.PointBounds
open MvPolynomial
variable {R k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n m d : ℕ}

theorem Test.count_atlas {Y Γ : Type*} [Finite Γ]
    (count : Count) (a : Test R (Fin n)) (c : R → k) (one : R) (hone : c one = 1)
    (K : IntermediateField (IntermediateField.adjoin ℚ (∅ : Set k)) k)
    [FiniteDimensional ℚ K] (hc : ∀ r, c r ∈ K)
    (x : Y → Fin n → k) (hinj : Function.Injective x)
    (hx : ∀ y, a.holds c (x y)) (hK : ∀ y i, x y i ∈ K)
    (e : ℕ) (he : e ≤ d)
    (ρ : Γ → Fin (2*m) → Fin (2*m) → ZMod (level m)) (hρ : Function.Injective ρ)
    (degree : Module.finrank ℚ K ≤ e * Nat.card Γ)
    (gt : ∀ b ∈ a.charts one, ∀ (L : Type) [Field L] [Algebra k L] (z : Option (Fin n) → L),
      (∀ p ∈ inverseChart (b.eqs c) (b.invert.poly c), aeval z p = 0) →
        GeneralType k (IntermediateField.adjoin k (Set.range z))) :
    Finite Y ∧ Nat.card Y ≤ atlasCount (a.atlas one) m d := by
  refine a.count_restricted c one hone (K : Set k) x hinj hx hK
    (a.inverse_mem_subfield K.toSubfield c hc one x hK) e he ρ hρ ?_
  intro b hb σ hσ hn deg
  exact count_chart count K σ (rank_empty_le K (degree.trans hσ)) hn _ deg (gt b hb)

end Q473Plus.Effect.Atlas
