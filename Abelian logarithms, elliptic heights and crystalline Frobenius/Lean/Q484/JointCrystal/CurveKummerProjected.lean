import Q484.JointCrystal.CurveKummer
import Q484.Height.MarkedFull

namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine
noncomputable section
variable {I K : Type} [Field K] (E E₀ : WeierstrassCurve.Affine K)
  (L : Type) [Field L] [Algebra K L] [DecidableEq L] [DecidableEq K]
  (p : ℕ) [Fact p.Prime]

theorem curveKummer_projected [LinearOrder I] [Fintype I]
    (basis : killedBy p (Point (E.baseChange L)) ≃+ (ZMod p × ZMod p))
    (P : I → E.Point) (q : Nat.Primes → ℕ → I → Point (E.baseChange L))
    (hq : ∀ l i, l.val • q l 0 i = weierstrassBasePoint E L (P i))
    (step : ∀ l n i, l.val • q l (n+1) i = q l n i)
    (div : Function.Surjective (fun a : Point (E.baseChange L) => p • a))
    (finiteIndex : 0 < (adelicKummerMap E L P q hq step).range.index)
    (large : (adelicKummerMap E L P q hq step).range.index < p)
    (ht : (2 : ZMod p) ≠ 0)
    (s : L ≃ₐ[K] L) (hs₀ : s ∈ weierstrassKernel E₀ L p)
    (hs : letI := weierstrassAction E L
          ∀ z : killedBy p (Point (E.baseChange L)), s • z.val = -z.val)
    {A : Type} [AddCommGroup A] [DistribMulAction (curveKernelPair E E₀ L p) A]
    (R Q : A) (hQ : p • Q = R) (fixed : ∀ g : curveKernelPair E E₀ L p, g • R = R)
    (b : killedBy p A ≃+ TorsionCoords I p)
    (projection : A →+ (I → Point (E.baseChange L)))
    (comm : letI := weierstrassAction E L
            ∀ (g : curveKernelPair E E₀ L p) y, projection (g • y) = fun i => g.val • projection y i)
    (proj : projection R = fun i => weierstrassBasePoint E L (P i))
    (hb : ∀ y, (b y).1 = coordinateKilledBy p I basis (torsionProjection p projection y)) :
    Function.Surjective (fun g : curveKernelPair E E₀ L p =>
      (b (divisionCocycle p R Q hQ fixed g)).1) := by
  letI := weierstrassAction E L
  letI : DistribMulAction (curveKernelPair E E₀ L p) (Point (E.baseChange L)) :=
    { smul := fun g y => g.val • y
      one_smul := fun y => one_smul (L ≃ₐ[K] L) y
      mul_smul := fun g h y => mul_smul g.val h.val y
      smul_zero := fun g => smul_zero g.val
      smul_add := fun g y z => smul_add g.val y z }
  let l : Nat.Primes := ⟨p, Fact.out⟩
  have pure : ∀ (g : curveKernelPair E E₀ L p) (z : I → Point (E.baseChange L)),
      p • z = 0 → g • z = z := by
    intro g z hz
    funext i
    exact g.property.1 ⟨z i, congrFun hz i⟩
  intro u
  obtain ⟨g,hg⟩ := curveKummer_pair E E₀ L p basis P q hq step div finiteIndex large ht s hs₀ hs u
  refine ⟨g,?_⟩
  change (b (divisionCocycle p R Q hQ fixed g)).1 = u
  rw [hb]
  apply (coordinateKilledBy p I basis).symm.injective
  rw [AddEquiv.symm_apply_apply]
  apply Subtype.ext
  have equiv : ∀ (g : curveKernelPair E E₀ L p) y, projection (g • y) = g • projection y := comm
  rw [projected_cocycle_any p projection equiv R Q hQ fixed pure (q l 0)
    (by rw [proj]; exact funext (hq l)) g]
  exact funext hg

end
end Q484.JointCrystal

