import Q473Plus.Volume.Hilbert
import Q473Plus.Volume.Assembly

open Filter Module

namespace Q473Plus.Volume

theorem boundary_span_pow {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (y t : R) (e : ℕ)
    (ht : Ideal.span {t} = IsLocalRing.maximalIdeal R)
    (hy : ∃ u : Rˣ, y = (u : R) * t ^ e) :
    Ideal.span {y} = IsLocalRing.maximalIdeal R ^ e := by
  obtain ⟨u, hu⟩ := hy
  rw [← ht, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton]
  exact Associated.symm ⟨u, (mul_comm _ _).trans hu.symm⟩

/-- Inputs at one fixed cover and boundary divisor. The polynomial,
component formula, projection and diagonal leading coefficient are
Stacks 0BEL, 33.45.1, .6, .7 and the discussion after .10.
The higher cohomology dimensions are indexed by degrees 1 through r. -/
structure BoundaryHilbertData {C : Type} (r : ℕ) (marked : Finset C)
    (e deg : C → ℕ) (base : ℝ) (m sections : ℕ → ℕ) where
  R : C → Type
  [ring : ∀ c, CommRing (R c)]
  [domain : ∀ c, IsDomain (R c)]
  [dvr : ∀ c, IsDiscreteValuationRing (R c)]
  y : ∀ c, R c
  t : ∀ c, R c
  uniformizer : ∀ c ∈ marked, Ideal.span {t c} = IsLocalRing.maximalIdeal (R c)
  equation : ∀ c ∈ marked, ∃ u : (R c)ˣ, y c = (u : R c) * t c ^ e c
  intersection : C → ℝ
  total : ℝ
  components : total = ∑ c ∈ marked,
    ((Module.length (R c) (R c ⧸ Ideal.span {y c})).toNat : ℝ) * intersection c
  projection : ∀ c ∈ marked, intersection c = deg c * base
  χ : ℕ → ℝ
  poly : Polynomial ℝ
  degree_bound : poly.natDegree ≤ r
  polynomial : ∀ a : ℕ, χ a = poly.eval (a : ℝ)
  diagonal : poly.coeff r = total / (r.factorial : ℝ)
  higher : ℕ → Fin r → ℕ
  euler : ∀ k, χ (m k) = (sections k : ℝ) +
    ∑ j : Fin r, (-1 : ℝ) ^ (j.val + 1) * higher (m k) j
  serre : ∃ N : ℕ, ∀ a ≥ N, ∀ j, higher a j = 0

theorem tower_boundary_hilbert {ι : Type} {r : ℕ} {m : ℕ → ℕ}
    (hm : Tendsto (fun k => (m k : ℝ)) atTop atTop)
    (data : ℕ → ∀ k, Restrictions ι (m k))
    {C : ι → ℕ → Type} (marked : ∀ v n, Finset (C v n))
    (e deg : ∀ v n, C v n → ℕ) (base : ι → ℝ)
    (D : ∀ n v, BoundaryHilbertData r (marked v n) (e v n) (deg v n)
      (base v) m (fun k => finrank ℂ ((data n k).W v))) :
    ∀ n v, ∃ p : Polynomial ℝ, p.natDegree ≤ r ∧
      p.coeff r = (base v / (r.factorial : ℝ)) *
        (↑(∑ c ∈ marked v n, e v n c * deg v n c : ℕ) : ℝ) ∧
      ∀ᶠ k in atTop, (finrank ℂ ((data n k).W v) : ℝ) = p.eval (m k : ℝ) := by
  intro n v
  let B := D n v
  letI := B.ring
  letI := B.domain
  letI := B.dvr
  refine ⟨B.poly, B.degree_bound, ?_, ?_⟩
  · have ht := boundary_intersection_from_lengths (marked v n) B.R
      (fun c => Ideal.span {B.y c}) (e v n) (deg v n) B.intersection
      (fun c hc => boundary_span_pow _ _ _ (B.uniformizer c hc) (B.equation c hc))
      B.components B.projection
    rw [B.diagonal, ht]
    ring
  · obtain ⟨N, hN⟩ := B.serre
    filter_upwards [hm.eventually (eventually_ge_atTop (N : ℝ))] with k hk
    have h : N ≤ m k := by exact_mod_cast hk
    rw [← B.polynomial, B.euler]
    simp [hN _ h]

end Q473Plus.Volume
