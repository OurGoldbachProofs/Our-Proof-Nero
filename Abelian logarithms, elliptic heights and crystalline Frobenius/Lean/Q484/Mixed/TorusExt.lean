import Q484.Mixed.DenseExt
import Q484.Mixed.Density

open CategoryTheory AlgebraicGeometry

namespace Q484.Mixed
open Q484.Local
variable {K Idx : Type} [Field K] [Fintype Idx]

theorem torus_reduced_of_independent (x : Idx → Kˣ)
    (hind : ∀ z : Idx → ℤ, (∏ i, (x i : K) ^ z i) = 1 → z = 0) :
    _root_.IsReduced (torusRing K Idx) := by
  constructor
  intro f hf
  apply laurent_cyclic_dense x hind
  intro n _
  exact _root_.IsReduced.eq_zero _ (hf.map (torusPoint (K := K) (fun i => x i ^ n)))

set_option backward.isDefEq.respectTransparency false in
theorem torus_point_support (y : Idx → Kˣ) :
    (schemeTorusPoints K K Idx y).left (⊥ : PrimeSpectrum K) =
      (chartPrime (K := K) (torusPoint y) : PrimeSpectrum (torusRing K Idx)) := by
  rw [schemeTorusPoints_left]
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro f
  exact Ideal.mem_bot

/-- Positive powers suffice to determine any morphism to a separated
K-scheme. In particular the target may be an abelian variety. -/
theorem torus_ext {Y : Over (Spec (.of K))} [IsSeparated Y.hom]
    (f g : schemeTorus K Idx ⟶ Y) (x : Idx → Kˣ)
    (hind : ∀ z : Idx → ℤ, (∏ i, (x i : K) ^ z i) = 1 → z = 0)
    (h : ∀ n : ℕ, 0 < n → schemeTorusPoints K K Idx (x ^ n) ≫ f =
      schemeTorusPoints K K Idx (x ^ n) ≫ g) : f = g := by
  letI : _root_.IsReduced (torusRing K Idx) := torus_reduced_of_independent x hind
  letI : AlgebraicGeometry.IsReduced (schemeTorus K Idx).left := by
    change AlgebraicGeometry.IsReduced (Spec (.of (torusRing K Idx)))
    infer_instance
  refine denseExtOver f g (fun n : ℕ => schemeTorusPoints K K Idx (x ^ (n + 1)))
    (fun _ => (⊥ : PrimeSpectrum K)) ?_ (fun n => h _ (Nat.succ_pos n))
  simp only [torus_point_support]
  exact torus_support_dense x hind

end Q484.Mixed
