import Q484.Curve.CanonicalOrders

namespace Q484.Curve
open Module MvPolynomial
open scoped Classical
variable {k : Type*} [Field k]

section
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra k R]
    {π : R} (irr : Irreducible π) (expand : R →ₐ[k] PowerSeries k)
    (param : expand π = PowerSeries.X)

include irr param in
theorem dvr_expansion_injective : Function.Injective expand := by
  apply (injective_iff_map_eq_zero expand).mpr
  intro a ha
  by_contra hn
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn irr
  rw [hu, map_mul, map_pow, param] at ha
  exact (mul_ne_zero (u.isUnit.map expand).ne_zero (pow_ne_zero n PowerSeries.X_ne_zero)) ha

include irr param in
theorem dvr_vanishing_iff (a : R) (n : ℕ) :
    π ^ n ∣ a ↔ ∀ i < n, PowerSeries.coeff i (expand a) = 0 := by
  constructor
  · intro h
    apply PowerSeries.X_pow_dvd_iff.mp
    simpa only [map_pow, param] using map_dvd expand h
  · intro h
    by_cases ha : a = 0
    · rw [ha]; exact dvd_zero _
    obtain ⟨m,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha irr
    have le : n ≤ m := by
      by_contra! hm
      have hz := h m hm
      rw [hu, map_mul, map_pow, param, PowerSeries.coeff_mul_X_pow', if_pos le_rfl,
        Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff] at hz
      exact ((u.isUnit.map expand).map PowerSeries.constantCoeff).ne_zero hz
    rw [hu]
    exact dvd_mul_of_dvd_right (pow_dvd_pow π le) _
end

variable {K σ ρ ι X : Type*} [CharZero k] [Field K] [Algebra k K]
    [Fintype ρ] [Fintype ι]

theorem mem_canonicalMinus_dvr (G : Submodule k (PowerSeries k))
    (R : X → Type*) [∀ x, CommRing (R x)] [∀ x, IsDomain (R x)]
    [∀ x, IsDiscreteValuationRing (R x)] [∀ x, Algebra k (R x)]
    (π : ∀ x, R x) (irr : ∀ x, Irreducible (π x))
    (expand : ∀ x, R x →ₐ[k] PowerSeries k) (param : ∀ x, expand x (π x) = PowerSeries.X)
    (germ : ∀ x, G →ₗ[k] R x) (jet : X → G →ₗ[k] PowerSeries k)
    (compat : ∀ x w, jet x w = expand x (germ x w))
    (D : X → ℕ) (w : G) :
    w.val ∈ canonicalMinus G jet D ↔ ∀ x, π x ^ D x ∣ germ x w := by
  constructor
  · rintro ⟨_,h⟩ x
    rw [dvr_vanishing_iff (irr x) (expand x) (param x), ← compat]
    exact h x
  · intro h
    refine ⟨w.property, fun x => ?_⟩
    rw [compat]
    exact (dvr_vanishing_iff (irr x) (expand x) (param x) _ _).mp (h x)

theorem dvr_canonical_orders (M : Matrix ρ ι (MvPolynomial σ k))
    {t : σ → K} (ht : AlgebraicIndependent k t)
    (V : Submodule k (ρ → k))
    (fixedSpace : V = ⨅ y : σ → k,
      ⨅ (_ : finrank k (columnsAt M y) = finrank K (columnsAt M t)), columnsAt M y)
    (small : finrank K (columnsAt M t) < Fintype.card ρ)
    (G : Submodule k (PowerSeries k)) [FiniteDimensional k G]
    (R : X → Type*) [∀ x, CommRing (R x)] [∀ x, IsDomain (R x)]
    [∀ x, IsDiscreteValuationRing (R x)] [∀ x, Algebra k (R x)]
    (π : ∀ x, R x) (irr : ∀ x, Irreducible (π x))
    (expand : ∀ x, R x →ₐ[k] PowerSeries k) (param : ∀ x, expand x (π x) = PowerSeries.X)
    (germ : ∀ x, G →ₗ[k] R x) (separate : ∀ x, Function.Injective (germ x))
    (finiteDivisor : ∀ w : G, w ≠ 0 → {x | π x ∣ germ x w}.Finite)
    (jet : X → G →ₗ[k] PowerSeries k)
    (compat : ∀ x w, jet x w = expand x (germ x w))
    (o : X) (atOrigin : ∀ w : G, jet o w = w.val)
    (sections : ∀ (D : X → ℕ) (s : Finset X), D o = 0 → (∀ x, x ∈ s ↔ D x ≠ 0) →
      ∃ F : Submodule k (PowerSeries k), FiniteDimensional k F ∧
        (∀ u ∈ canonicalMinus G jet D, ∀ f ∈ F, u*f ∈ G) ∧
        finrank k F + finrank k G =
          (∑ x ∈ s, D x) + 1 + finrank k (canonicalMinus G jet D))
    (pull : Module.Dual k ((ρ → k) ⧸ V) →ₗ[k] G) (inj : Function.Injective pull)
    (ordinary : ∃ l, PowerSeries.coeff 0 (pull l).val ≠ 0)
    (points : Set X) (c : X → ℕ → ρ → k) (constant : ∀ x ∈ points, c x 0 = 0)
    (deriv : ∀ x ∈ points, ∀ l n, PowerSeries.coeff n (jet x (pull l)) =
      l (V.mkQ (differentialCoeffs (c x) n))) :
    ∃ D : X → ℕ, {x | D x ≠ 0}.Finite ∧
      (∀ x, (∀ l, π x ^ D x ∣ germ x (pull l)) ∧
        ∃ l, ¬ π x ^ (D x + 1) ∣ germ x (pull l)) ∧
      (∀ x ∈ points, ExactSeriesOrder (annihilatorIdeal (columnsAt M t)
        (fun n i => algebraMap k K (c x n i))) (D x + 1)) ∧
      (∑' x : points, D x.val) ≤
        2 * finrank k G - 2 * (finrank k (ρ → k) - finrank k V) ∧
      (finrank k G = finrank k (ρ → k) → V = ⊥ → ∀ x ∈ points,
        ExactSeriesOrder (annihilatorIdeal (columnsAt M t)
          (fun n i => algebraMap k K (c x n i))) 1) := by
  have faithful (x : X) : Function.Injective (jet x) := by
    intro a b h
    rw [compat, compat] at h
    exact separate x (dvr_expansion_injective (irr x) (expand x) (param x) h)
  have finiteZeros (w : G) (hw : w ≠ 0) :
      {x | PowerSeries.coeff 0 (jet x w) = 0}.Finite := by
    apply (finiteDivisor w hw).subset
    intro x hx
    change PowerSeries.coeff 0 (jet x w) = 0 at hx
    rw [compat] at hx
    change π x ∣ germ x w
    rw [← pow_one (π x), dvr_vanishing_iff (irr x) (expand x) (param x)]
    intro i hi
    rwa [show i = 0 by omega]
  obtain ⟨D,fin,hmin,rest⟩ := canonical_orders M ht V fixedSpace small G jet faithful
    finiteZeros o atOrigin sections pull inj ordinary points c constant deriv
  refine ⟨D,fin,fun x => ?_,rest⟩
  constructor
  · intro l
    rw [dvr_vanishing_iff (irr x) (expand x) (param x)]
    intro i hi
    rw [← compat]
    exact (hmin x).1 i hi l
  · obtain ⟨l,hl⟩ := (hmin x).2
    refine ⟨l,fun hd => hl ?_⟩
    rw [compat]
    exact (dvr_vanishing_iff (irr x) (expand x) (param x) _ _).mp hd _ (Nat.lt_succ_self _)

end Q484.Curve
