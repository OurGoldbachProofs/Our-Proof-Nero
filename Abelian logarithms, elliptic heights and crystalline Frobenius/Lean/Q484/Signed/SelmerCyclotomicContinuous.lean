import Q484.Signed.SelmerCyclotomicStrict
import Q484.Signed.SelmerContinuousClaim
namespace Q484.Signed
open scoped PowerSeries.WithPiTopology
local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

variable {G M H J : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup H] [AddCommGroup J] {p : ℕ} [Fact p.Prime] [Module (PowerSeries ℤ_[p]) J]
    (N : Subgroup G) [N.Normal] (A : AddSubgroup (N → M))
    (locInf : (N → M) → H)
    (tate : J →+ H →+ AddCircle (1 : ℚ))
    (col : Fin 2 → J →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (hloc : ∀ a b, a ∈ signedCocycles N M → b ∈ signedCocycles N M →
      locInf (a + b) = locInf a + locInf b)
    (γ : G) (u : (PowerSeries ℤ_[p])ˣ)
    (cov : ∀ b : N → M, b ∈ signedCocycles N M →
      ∀ j : J, tate j (locInf (fun n : N => γ • b (signedConj N γ n))) =
        tate (u.val • j) (locInf b))

/- Apply the strict Selmer criterion at the given sign. The continuation is
the strict theorem with the arithmetic data fixed and only its two scalar
compatibilities and its generator identity left to supply. -/
include cov in
theorem selmer_cyclotomic_continuous (perfect : Function.Surjective tate)
    (hz : ∀ m, locInf (signedCoboundary N M m) = 0)
    (hu : u.val * (PowerSeries.X + 1) = 1) (contT : continuousTateAction p tate)
    (i : Fin 2) :
    let away := cyclotomicAway N A
    let S := selmerStrictGroup away locInf hloc
    let B := fun j => selmerSignedGroup away locInf tate (col j) hloc
    let inc := fun j => selmerStrictInclusion away locInf hloc tate (col j)
    let loc := fun j => selmerStrictLoc away locInf hloc tate (col j) hz
    let σ := cyclotomicStableEquiv (cyclotomicConj N M γ) (B i)
      (cyclotomic_signed_stable N A locInf tate (col i) hloc γ u cov)
    ∀ [Module (PowerSeries ℤ_[p]) (KummerChar S)]
      [∀ j, Module (PowerSeries ℤ_[p]) (KummerChar (B j))],
      continuousDualAction p S (cyclotomicConj N M γ) →
      (∀ j, continuousDualAction p (B j) (cyclotomicConj N M γ)) →
      ∀ {P : Prop},
      ((∀ j (r : PowerSeries ℤ_[p]) (χ : KummerChar (B j)) (x : S),
        (r • χ) (inc j x) = (r • kummerPull (inc j) χ) x) →
      (∀ j (r : PowerSeries ℤ_[p]) (z : J),
        kummerPull (loc j) (tate (r • z)) = r • kummerPull (loc j) (tate z)) →
      (∀ (χ : KummerChar (B i)) b,
        ((PowerSeries.X : PowerSeries ℤ_[p]) • χ) (σ b) + χ (σ b) = χ b) → P) → P := by
  intro away S B inc loc σ _ _ hs hb P applyStrict
  have laws := continuousStrictInputs N A locInf tate col hloc γ u cov perfect hz hu contT hs hb
  exact applyStrict laws.1 laws.2
    (continuousSelmerPairing p (B i) (cyclotomicConj N M γ) σ (fun _ => rfl) (hb i))

include cov in
theorem selmer_continuous_finite (perfect : Function.Surjective tate)
    (surj : ∀ j, Function.Surjective (col j))
    (hz : ∀ m, locInf (signedCoboundary N M m) = 0)
    (hu : u.val * (PowerSeries.X + 1) = 1) (contT : continuousTateAction p tate) :
    let away := cyclotomicAway N A
    let S := selmerStrictGroup away locInf hloc
    let B := fun j => selmerSignedGroup away locInf tate (col j) hloc
    ∀ [Module (PowerSeries ℤ_[p]) (KummerChar S)]
      [∀ j, Module (PowerSeries ℤ_[p]) (KummerChar (B j))],
      continuousDualAction p S (cyclotomicConj N M γ) →
      (∀ j, continuousDualAction p (B j) (cyclotomicConj N M γ)) →
      ∀ {C : Type*} [Zero C] (analytic : Fin 2 → C),
      (∃ j, analytic j ≠ 0) →
      (∀ j, analytic j ≠ 0 → Module.Finite (PowerSeries ℤ_[p]) (KummerChar (B j))) →
      ∀ j, Module.Finite (PowerSeries ℤ_[p]) (KummerChar (B j)) := by
  intro away S B _ _ hs hb C _ analytic someNonzero sprung i
  refine selmer_cyclotomic_continuous N A locInf tate col hloc γ u cov perfect hz hu contT i hs hb ?_
  intro hsmul lin _
  exact selmer_strict_finite away locInf hloc tate col hz perfect surj hsmul lin
    analytic someNonzero sprung i

end Q484.Signed
