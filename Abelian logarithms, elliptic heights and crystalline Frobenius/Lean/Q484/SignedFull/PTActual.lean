import Q484.Signed.SelmerStrictExact
import Q484.SignedFull.PTQuotient

namespace Q484.Signed

/- Sprung 7.14, proof (3), at the local quotient, on the nonzero sign.
The right hand map is restriction of characters to the strict subgroup. -/
set_option maxHeartbeats 1600000 in
theorem selmer_actual_pt {N M H : Type*} [Group N] [TopologicalSpace N] [AddCommGroup M]
    [DistribMulAction N M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [AddCommGroup H] (away : AddSubgroup (N → M)) (locInf : (N → M) → H)
    (hloc : ∀ a b, a ∈ signedCocycles N M → b ∈ signedCocycles N M →
      locInf (a + b) = locInf a + locInf b)
    {J : Type*} [AddCommGroup J] {p : ℕ} [Fact p.Prime]
    [Module (PowerSeries ℤ_[p]) J] (tate : J →+ H →+ AddCircle (1 : ℚ))
    (col : Fin 2 → J →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (hz : ∀ m, locInf (signedCoboundary N M m) = 0)
    (perfect : Function.Surjective tate) 
    {G : Type*} [AddCommGroup G] [Module (PowerSeries ℤ_[p]) G]
    (restriction : G →ₗ[PowerSeries ℤ_[p]] J) :
    let S := selmerStrictGroup away locInf hloc
    let B := fun j => selmerSignedGroup away locInf tate (col j) hloc
    let inc := fun j => selmerStrictInclusion away locInf hloc tate (col j)
    let loc := fun j => selmerStrictLoc away locInf hloc tate (col j) hz
    ∀ [Module (PowerSeries ℤ_[p]) (KummerChar S)]
      [∀ j, Module (PowerSeries ℤ_[p]) (KummerChar (B j))]
      (hsmul : ∀ j (r : PowerSeries ℤ_[p]) (χ : KummerChar (B j)) (x : S),
        (r • χ) (inc j x) = (r • kummerPull (inc j) χ) x)
      (lin : ∀ j (r : PowerSeries ℤ_[p]) (z : J),
        kummerPull (loc j) (tate (r • z)) = r • kummerPull (loc j) (tate z))
      {A : Type*} [Zero A] (analytic : Fin 2 → A)
      (sprung : ∀ i, analytic i ≠ 0 → ∀ z,
        (∀ b, tate z (loc i b) = 0) ↔ ∃ m, col i (restriction m) = col i z),
      let k := fun i => selmerStrictRestrict (PowerSeries ℤ_[p]) S (B i)
        (selmerStrict_le away locInf hloc tate (col i)) (hsmul i)
      ∀ i, analytic i ≠ 0 → ∃ j : (J ⧸ LinearMap.ker (col i)) →ₗ[PowerSeries ℤ_[p]] KummerChar (B i),
        Function.Exact ((LinearMap.ker (col i)).mkQ.comp restriction) j ∧
        Function.Exact j (k i) ∧ Function.Surjective (k i) := by
  intro S B inc loc _ _ hsmul lin A _ analytic sprung k i hi
  have inj : Function.Injective (inc i) := fun x y he =>
    Subtype.ext (congrArg (fun b : B i => b.val) he)
  exact pt_dual_quotient (R := PowerSeries ℤ_[p]) (S := ↥S) (B := ↥(B i)) (inc i) (loc i)
    inj (selmerStrictExact away locInf hloc tate (col i) hz)
    (k i) (fun _ => rfl) tate perfect (col i) restriction (lin i) (sprung i hi)

#print axioms selmer_actual_pt
end Q484.Signed
