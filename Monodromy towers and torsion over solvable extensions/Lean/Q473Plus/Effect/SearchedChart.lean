import Q473Plus.Effect.FrameSearch
import Q473Plus.Effect.JointChart
import Q473Plus.Effect.CountAtlas
namespace Q473Plus.Effect.Atlas
open UniformBombieriLang.BirationalTypes UniformBombieriLang.UniformPoints.PointBounds
open MvPolynomial
variable {R k Ω L : Type} [Field k] [CharZero k] [Field Ω] [IsAlgClosed Ω]
  [Algebra k Ω] [Field L] [Algebra k L] {p m d : ℕ}

theorem acceptable.general (c : R → k) (one : R) (hone : c one = 1)
    {valid : (Fin p → Ω) → Prop} {orbit : (Fin p → Ω) → (Fin p → Ω) → Prop}
    {A B : PresentationCode R p}
    (candidate : acceptable c valid orbit A) (model : acceptable c valid orbit B)
    (f : L →ₐ[k] Ω)
    (true_chart : ∀ t y, Joint.relation B.2.2.2 c t y → ∀ W : IntermediateField k L,
      W.map f = IntermediateField.adjoin k (Set.range y) → GeneralType k W)
    (b : Basic R (Fin A.1)) (hb : b ∈ A.2.2.1.charts one)
    (z : Option (Fin A.1) → L)
    (hz : ∀ q ∈ inverseChart (b.eqs c) (b.invert.poly c), aeval z q = 0) :
    GeneralType k (IntermediateField.adjoin k (Set.range z)) := by
  unfold acceptable at candidate model
  exact Joint.general_chart A.2.2.2 B.2.2.2 A.2.2.1 c one hone
    candidate.separates model.separates candidate.covered
    (fun t x h => model.full t (candidate.source t x h)) f true_chart b hb z hz

theorem count_searched [Encodable R] [IsAlgClosed k] {Y Γ : Type*} [Finite Γ]
    (count : Count) (c : R → k) (one : R) (hone : c one = 1)
    (K : IntermediateField (IntermediateField.adjoin ℚ (∅ : Set k)) k)
    [FiniteDimensional ℚ K] (hc : ∀ r, c r ∈ K)
    (check : PresentationCode R p → Bool) (witness : ∃ c, check c = true)
    (e : ℕ) (he : e ≤ d)
    (ρ : Γ → Fin (2*m) → Fin (2*m) → ZMod (level m)) (hρ : Function.Injective ρ)
    (degree : Module.finrank ℚ K ≤ e * Nat.card Γ)
    (rational : ∀ A, check A = true → ∃ x : Y → Fin A.1 → k,
      Function.Injective x ∧ (∀ y, A.2.2.1.holds c (x y)) ∧ ∀ y i, x y i ∈ K)
    (gt : ∀ A, check A = true → ∀ b ∈ A.2.2.1.charts one,
      ∀ (F : Type) [Field F] [Algebra k F] (z : Option (Fin A.1) → F),
      (∀ q ∈ inverseChart (b.eqs c) (b.invert.poly c), aeval z q = 0) →
        GeneralType k (IntermediateField.adjoin k (Set.range z))) :
    Finite Y ∧ Nat.card Y ≤ presentationBound one check witness m d := by
  let hit := findPresentation one check witness
  obtain ⟨x,hi,hx,hk⟩ := rational hit.val hit.property
  exact Test.count_atlas count hit.val.2.2.1 c one hone K hc x hi hx hk e he ρ hρ degree
    (gt hit.val hit.property)

end Q473Plus.Effect.Atlas
