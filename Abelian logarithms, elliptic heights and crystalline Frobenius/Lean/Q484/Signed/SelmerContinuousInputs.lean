import Q484.Signed.SelmerContinuousBridge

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

def continuousDualAction (p : ℕ) [Fact p.Prime] {T : Type*} [AddCommGroup T]
    (C : AddSubgroup T) [Module (PowerSeries ℤ_[p]) (KummerChar C)] (e : T ≃+ T) : Prop :=
  (∀ (χ : KummerChar C) b, Continuous (fun r : PowerSeries ℤ_[p] => (r • χ) b)) ∧
  ∀ (χ : KummerChar C) (x y : C), y.val = e x.val →
    ((PowerSeries.X : PowerSeries ℤ_[p]) • χ) y + χ y = χ x

def continuousTateAction (p : ℕ) [Fact p.Prime] {J H : Type*} [AddCommGroup J]
    [Module (PowerSeries ℤ_[p]) J] [AddCommGroup H] (t : J →+ H →+ AddCircle (1 : ℚ)) : Prop :=
  ∀ (z : J) (w : H), Continuous (fun r : PowerSeries ℤ_[p] => t (r • z) w)

include cov in
theorem continuousStrictInputs (perfect : Function.Surjective tate)
    (hz : ∀ m, locInf (signedCoboundary N M m) = 0)
    (hu : u.val * (PowerSeries.X + 1) = 1) (contT : continuousTateAction p tate) :
    let away := cyclotomicAway N A
    let S := selmerStrictGroup away locInf hloc
    let B := fun j => selmerSignedGroup away locInf tate (col j) hloc
    let inc := fun j => selmerStrictInclusion away locInf hloc tate (col j)
    let loc := fun j => selmerStrictLoc away locInf hloc tate (col j) hz
    ∀ [Module (PowerSeries ℤ_[p]) (KummerChar S)]
      [∀ j, Module (PowerSeries ℤ_[p]) (KummerChar (B j))],
      continuousDualAction p S (cyclotomicConj N M γ) →
      (∀ j, continuousDualAction p (B j) (cyclotomicConj N M γ)) →
      (∀ j (r : PowerSeries ℤ_[p]) (χ : KummerChar (B j)) (x : S),
        (r • χ) (inc j x) = (r • kummerPull (inc j) χ) x) ∧
      (∀ j (r : PowerSeries ℤ_[p]) (z : J),
        kummerPull (loc j) (tate (r • z)) = r • kummerPull (loc j) (tate z)) := by
  intro away S B inc loc _ _ hs hb
  let τ := cyclotomicStableEquiv (cyclotomicConj N M γ) S
    (cyclotomicStrictStable N A locInf tate hloc γ u cov perfect)
  let σ := fun j : Fin 2 => cyclotomicStableEquiv (cyclotomicConj N M γ) (B j)
    (cyclotomic_signed_stable N A locInf tate (col j) hloc γ u cov)
  constructor
  · intro j
    exact selmerStrictSmul p (inc j) (σ j) τ (fun _ => rfl)
      (fun χ b => (hb j).2 χ b (σ j b) rfl)
      (fun χ b => hs.2 χ b (τ b) rfl) (hb j).1 hs.1
  · intro j
    exact cyclotomicLocalLinear N A locInf tate (col j) hloc γ u cov hz hu contT
      (fun χ b => (hb j).2 χ b (σ j b) rfl) (hb j).1

end Q484.Signed
