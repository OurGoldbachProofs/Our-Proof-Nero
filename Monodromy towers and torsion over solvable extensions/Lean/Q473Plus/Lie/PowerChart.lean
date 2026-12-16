import Q473Plus.Lie.Primitive
import Q473Plus.Lie.CommonDenom
namespace Q473Plus.Lie.Greenberg
open Polynomial

theorem power_chart (A K : Type*) {E ι : Type*} [CommRing A] [IsDomain A]
    [Field K] [Field E] [Algebra A K] [IsFractionRing A K]
    [Algebra K E] [FiniteDimensional K E] [Algebra.IsSeparable K E]
    [Fintype ι] (y : ι → E) :
    ∃ z : E, ∃ M : A[X], M.Monic ∧ 0 < M.natDegree ∧
      (∀ g : A[X], aeval z (g.map (algebraMap A K)) = 0 → M ∣ g) ∧
      ∃ q : A, q ≠ 0 ∧ ∃ v : ι → A[X], ∀ i,
        aeval z ((v i).map (algebraMap A K)) =
          algebraMap K E (algebraMap A K q) * y i := by
  obtain ⟨z,M,hm,hd,hz,hw⟩ := integral_primitive A K E
  choose w he using fun i => hw (y i)
  obtain ⟨q,hq,v,hv⟩ := simultaneous A w
  refine ⟨z,M,hm,hd,remainder_zero _ (IsFractionRing.injective A K) z M hm hz,q,hq,v,?_⟩
  intro i
  rw [hv,map_mul,aeval_C,← he i]

end Q473Plus.Lie.Greenberg
