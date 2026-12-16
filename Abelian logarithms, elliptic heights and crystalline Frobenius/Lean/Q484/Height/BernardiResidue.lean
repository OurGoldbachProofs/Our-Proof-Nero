import Q484.Height.BernardiSmoothProduct

namespace Q484.Height
open IsLocalRing

/-- A smooth reduction at the first integral point excludes simultaneous
vanishing of both numerator values. No condition on the residue characteristic. -/
theorem bernardi_residue {K R : Type*} [Field K] [CommRing R] [IsLocalRing R]
    (W : WeierstrassCurve.Affine R) (j : R →+* K) (v : AddValuation K (WithTop ℤ))
    (units : ∀ r : R, IsUnit r → v (j r) = 0)
    (x u : K)
    (chart : 0 ≤ v x → 0 ≤ v u →
      ∃ a b c : R, j a = x ∧ j c = u ∧
      (W.map (residue R)).Nonsingular (residue R a) (residue R b))
    (hx : 0 ≤ v x) (hu : 0 ≤ v u) (hd : 0 < v (x-u)) :
    v (bernardiSumNum (W.map j) x u) = 0 ∨ v (bernardiProdNum (W.map j) x u) = 0 := by
  obtain ⟨a,b,c,rfl,rfl,h⟩ := chart hx hu
  have eq : residue R a = residue R c := by
    rw [← sub_eq_zero,← map_sub]
    by_contra hn
    have hz := units _ ((residue_ne_zero_iff_isUnit _).mp hn)
    rw [map_sub] at hz
    exact hd.ne' hz
  rw [← bernardiSumNum_map,← bernardiProdNum_map]
  exact (bernardiSmoothProduct W h eq).imp (units _) (units _)

end Q484.Height
