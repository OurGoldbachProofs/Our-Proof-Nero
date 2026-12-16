import Q484.Signed.SelmerStrictExact
import Q484.Signed.SelmerLocalCyclic
import Q484.Signed.SelmerFiniteSigns

namespace Q484.Signed

set_option maxHeartbeats 1600000 in
theorem selmer_strict_finite {N M H : Type*} [Group N] [TopologicalSpace N] [AddCommGroup M]
    [DistribMulAction N M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [AddCommGroup H] (away : AddSubgroup (N → M)) (locInf : (N → M) → H)
    (hloc : ∀ a b, a ∈ signedCocycles N M → b ∈ signedCocycles N M →
      locInf (a + b) = locInf a + locInf b)
    {J : Type*} [AddCommGroup J] {p : ℕ} [Fact p.Prime]
    [Module (PowerSeries ℤ_[p]) J] (tate : J →+ H →+ AddCircle (1 : ℚ))
    (col : Fin 2 → J →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (hz : ∀ m, locInf (signedCoboundary N M m) = 0)
    (perfect : Function.Surjective tate) (surj : ∀ j, Function.Surjective (col j)) :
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
      {A : Type*} [Zero A] (analytic : Fin 2 → A) (someNonzero : ∃ j, analytic j ≠ 0)
      (sprung : ∀ j, analytic j ≠ 0 → Module.Finite (PowerSeries ℤ_[p]) (KummerChar (B j))),
      ∀ j, Module.Finite (PowerSeries ℤ_[p]) (KummerChar (B j)) := by
  intro S B inc loc _ _ hsmul lin A _ analytic someNonzero sprung
  let k := fun j => selmerStrictRestrict (PowerSeries ℤ_[p]) S (B j)
    (selmerStrict_le away locInf hloc tate (col j)) (hsmul j)
  refine selmer_finite_signs (X := fun j => KummerChar (B j)) analytic k someNonzero
    (fun j hj => ⟨sprung j hj, selmerStrictRestrict_surjective (PowerSeries ℤ_[p]) S (B j)
      (selmerStrict_le away locInf hloc tate (col j)) (hsmul j)⟩) ?_
  intro j _
  refine selmer_local_quotient (R := PowerSeries ℤ_[p]) (X := ↥(LinearMap.ker (k j))) ?_
  have hi : Function.Injective (inc j) := fun x y he =>
    Subtype.ext (congrArg (fun b : B j => b.val) he)
  refine selmer_local_cyclic (R := PowerSeries ℤ_[p]) (S := ↥S) (B := ↥(B j)) (inc j) (loc j) hi
    (selmerStrictExact away locInf hloc tate (col j) hz) (k j) (fun _ => rfl)
    tate perfect (col j) (surj j) ?_ (lin j)
  intro z hz' b
  obtain ⟨a, ha, he⟩ := b.property
  have ev : loc j b = locInf a :=
    selmerStrictLoc_apply away locInf hloc tate (col j) hz b a ha.1 he
  rw [ev]
  exact ha.2.2 ⟨z, hz'⟩

end Q484.Signed
