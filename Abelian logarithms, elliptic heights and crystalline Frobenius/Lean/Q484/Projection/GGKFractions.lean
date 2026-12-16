import Q484.Geometry.BasicDenominator

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection

/-- One power of the defining section clears every denominator on the basic open. -/
theorem ggk_fractions {X : Scheme.{0}} {U V : X.Opens}
    (hU : IsAffineOpen U) (r : Γ(X, U)) (h : X.basicOpen r ≤ V)
    {J : Type} [Finite J] (s : J → Γ(X, V)) :
    ∃ (n : ℕ) (b : J → Γ(X, U)), ∀ j,
      X.presheaf.map (homOfLE (X.basicOpen_le r)).op (b j) =
        X.presheaf.map (homOfLE (X.basicOpen_le r)).op (r ^ n) *
          X.presheaf.map (homOfLE h).op (s j) := by
  classical
  let _ := Fintype.ofFinite J
  choose m a ha using fun j => Q484.Geometry.basicDenominator hU r
    (X.presheaf.map (homOfLE h).op (s j))
  let n := Finset.univ.sup m
  refine ⟨n, fun j => r ^ (n - m j) * a j, fun j => ?_⟩
  have hj : m j ≤ n := Finset.le_sup (f := m) (Finset.mem_univ j)
  rw [map_mul, map_pow, ha j, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj, map_pow]

end Q484.Projection
