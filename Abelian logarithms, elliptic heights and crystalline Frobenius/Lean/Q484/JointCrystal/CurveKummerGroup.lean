import Q484.JointCrystal.CurveKummerProjected


namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine
noncomputable section
variable {I K : Type} [Field K] (E E₀ : WeierstrassCurve.Affine K)
  (L : Type) [Field L] [Algebra K L] [DecidableEq L] [DecidableEq K]
  (p : ℕ) [Fact p.Prime]

open Q484.Crystal
variable [LinearOrder I] [Fintype I]
theorem curveKummer_full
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
    (hb : ∀ y, (b y).1 = coordinateKilledBy p I basis (torsionProjection p projection y))
    (e : ZMod p) (he : e ≠ 0) (n : ℤ) (hn : (n : ZMod p) ≠ 0)
    (duality : ∀ (g : curveKernelPair E E₀ L p) (z : killedBy p A) (j : PairIndex I)
      (x : ZMod p) (w : ZMod p × ZMod p),
      characterPair (e : ZMod p) j (b (torsionTranslate p g z)) x
        (w + x • (b (divisionCocycle p R Q hQ fixed g)).1 j.val.2) =
          characterPair (e : ZMod p) j (b z) x w)
    (hq' : p • (n • Q) = n • R)
    (base : ∀ g : curveKernelPair E E₀ L p, g • (n • R) = n • R) :
    ∀ u c, ∃ g : curveKernelPair E E₀ L p, ∀ z, withPureCopies
      (markedInBasis p (n • R) base (mOneBasis p (n • R) (n • Q) hq' b)) g z =
      heisenberg e (n : ZMod p) u c z := by
  obtain ⟨_,_,full⟩ := marked_full_image p R Q hQ fixed b e he n hn ht
    (curveKummer_projected E E₀ L p basis P q hq step div finiteIndex large ht s hs₀ hs
      R Q hQ fixed b projection comm proj hb) duality
  exact full

end
end Q484.JointCrystal
