import Q473Plus.Volume.Hyperplane
import Q473Plus.Volume.RankDescent

open Module Filter Topology

namespace Q473Plus.Volume

/-- A finite map with section spaces viewed in rational frames.
The pole-clearing conditions are on individual basis elements
and dual coefficients. -/
structure FiniteModel (K : Type) [Field K] [Algebra ℂ K]
    (sections : ℕ → Submodule ℂ K) (m : ℕ → ℝ) (r d : ℕ) where
  L : Type
  [field : Field L]
  [algebraC : Algebra ℂ L]
  [algebraK : Algebra K L]
  [tower : IsScalarTower ℂ K L]
  basis : Basis (Fin d) K L
  lower : ℕ → Submodule ℂ K
  upper : ℕ → Submodule ℂ K
  pull : ℕ → Submodule ℂ L
  [lowerFinite : ∀ k, FiniteDimensional ℂ (lower k)]
  [upperFinite : ∀ k, FiniteDimensional ℂ (upper k)]
  [pullFinite : ∀ k, FiniteDimensional ℂ (pull k)]
  basisBound : ∀ k i, ∀ f ∈ lower k, f • basis i ∈ pull k
  dualBound : ∀ k, ∀ f ∈ pull k, ∀ i, basis.equivFun f i ∈ upper k
  minus : ∀ k, MemberRestriction (lower k) (sections k)
  plus : ∀ k, MemberRestriction (sections k) (upper k)
  p : Polynomial ℝ
  q : Polynomial ℝ
  pdeg : p.natDegree ≤ r
  qdeg : q.natDegree ≤ r
  pHilbert : ∀ᶠ k in atTop, (finrank ℂ (minus k).Ample : ℝ) = p.eval (m k)
  qHilbert : ∀ᶠ k in atTop, (finrank ℂ (plus k).Ample : ℝ) = q.eval (m k)

namespace FiniteModel
attribute [instance] field algebraC algebraK tower lowerFinite upperFinite pullFinite
variable {K : Type} [Field K] [Algebra ℂ K] {sections : ℕ → Submodule ℂ K}
    [∀ k, FiniteDimensional ℂ (sections k)] {m : ℕ → ℝ} {r d : ℕ}
    (F : FiniteModel K sections m r d)

theorem volume (hm : Tendsto m atTop atTop) (hp : ∀ k, 0 < m k)
    {base : ℝ} (hs : Tendsto (fun k => (Nat.factorial (r+1) : ℝ) / (m k) ^ (r+1) *
      finrank ℂ (sections k)) atTop (𝓝 base)) :
    Tendsto (fun k => (Nat.factorial (r+1) : ℝ) / (m k) ^ (r+1) *
      finrank ℂ (F.pull k)) atTop (𝓝 ((d : ℝ) * base)) :=
  finite_volume_formula F.basis F.lower sections F.upper F.pull F.basisBound F.dualBound
    hm hp F.p F.q F.pdeg F.qdeg
    (MemberRestriction.asymptotic F.minus F.p m F.pHilbert)
    (MemberRestriction.asymptotic F.plus F.q m F.qHilbert) hs

end FiniteModel
end Q473Plus.Volume
