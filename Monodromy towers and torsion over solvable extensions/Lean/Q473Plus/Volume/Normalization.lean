import Q473Plus.Volume.Branches

namespace Q473Plus.Volume

/-- The selected normalized branch N is integral over the original
ring R and embeds in the root field K. Its embedding lands in the
integral closure S, where the coordinate equation is a pure power. -/
theorem normalization_coordinate_prime
    {R N S K : Type*} [CommRing R] [CommRing N] [CommRing S] [Field K]
    [Algebra R N] [Algebra R S] [Algebra R K] [Algebra N K] [Algebra S K]
    [IsScalarTower R N K] [IsScalarTower R S K]
    [Algebra.IsIntegral R N] [IsIntegralClosure S R K] [IsDomain S]
    (hinj : Function.Injective (algebraMap N K))
    (x : R) (t : S) (n : ℕ) (hn : 0 < n)
    (heq : algebraMap R S x = t ^ n) (ht : (Ideal.span ({t} : Set S)).IsPrime) :
    ∃ J : Ideal N, IsLeast {P : Ideal N | P.IsPrime ∧ algebraMap R N x ∈ P} J := by
  let f : N →ₐ[R] S := IsIntegralClosure.lift R S K
  have hf : Function.Injective f := by
    intro a b hab
    apply hinj
    rw [← IsIntegralClosure.algebraMap_lift R S K a,
      ← IsIntegralClosure.algebraMap_lift R S K b]
    exact congrArg (algebraMap S K) hab
  letI : Algebra N S := f.toAlgebra
  haveI : IsScalarTower R N S :=
    IsScalarTower.of_algebraMap_eq fun y => (f.commutes y).symm
  haveI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R K
  haveI : Algebra.IsIntegral N S := Algebra.IsIntegral.tower_top (R := R)
  have he : algebraMap N S (algebraMap R N x) = t ^ n :=
    (f.commutes x).trans heq
  exact ⟨_, kummer_coordinate_prime (R := N) (S := S) hf
    (algebraMap R N x) t n hn he ht⟩

end Q473Plus.Volume
