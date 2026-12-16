import Q473Plus.Effect.ShortMinimum
import Q473Plus.Effect.ShortFrame
import Q473Plus.Effect.RankMatch

namespace Q473Plus.Effect.Coleman
def shortCap (m C : ℕ) : ℕ := (primeCutoff C ^ 2)^(4*m^2-1) * (2*m)
end Q473Plus.Effect.Coleman

namespace Q473Plus.Effect.Coleman
open Module Q473.Polar
variable {R Y W : Type*} [NormedRing R] [NormedSpace ℚ R] [FiniteDimensional ℚ R]
  [StarRing R] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [Finite Y] {m C disc : ℕ}

theorem frame_of_polarized_order (L : Subring R) [Module.Finite ℤ L.toAddSubgroup]
    (starClosed : ∀ z ∈ L, star z ∈ L)
    (hm : 0 < m) (hcard : Nat.card Y ≤ C) (μ : ℕ → ℝ)
    (hrank : 0 < finrank ℤ L.toAddSubgroup) (hcap : finrank ℤ L.toAddSubgroup ≤ 4*m^2)
    (unit : ‖(1:R)‖ = Real.sqrt (2*m)) (first : μ 1 ≤ Real.sqrt (2*m))
    (minima : ∀ k : ℕ, 1 ≤ k → k < finrank ℤ L.toAddSubgroup → μ k < μ (k+1) →
      MinimaRanks L.toAddSubgroup k (μ k) (μ (k+1)))
    (embed : (Fin 4 → R) →+ W) (norm : ∀ x, energy x = ‖embed x‖^2)
    (discrete : DiscreteTopology (embed '' (fourIntegral L.toAddSubgroup : Set (Fin 4 → R))))
    (point : L → PolarPrime (primeCutoff C) → Y)
    (polar : ∀ z : L, ∀ s t : PolarPrime (primeCutoff C), point z s = point z t →
      ∃ f : (Fin 4 → R) ≃ₗ[ℚ] (Fin 4 → R),
        (∀ x, f x ∈ fourIntegral L.toAddSubgroup ↔ x ∈ fourIntegral L.toAddSubgroup) ∧
        ∀ x, energy (reblock (polarT t.prime.ne_zero t.a t.c (skew z.val)) (f x)) =
          energy (reblock (polarT s.prime.ne_zero s.a s.c (skew z.val)) x))
    (attained : finrank ℤ L.toAddSubgroup ≤
      finrank ℚ (shortSpan L.toAddSubgroup (μ (finrank ℤ L.toAddSubgroup)))) :
    ∃ b : Fin (finrank ℤ L.toAddSubgroup) → L, (∀ i, ‖(b i : R)‖ ≤ shortCap m C) ∧
      (∀ x : L, ∃ n : ℤ, n ≠ 0 ∧ ∃ c : Fin (finrank ℤ L.toAddSubgroup) → ℤ,
        n • x = ∑ i, c i • b i) ∧
      (∀ c : Fin (finrank ℤ L.toAddSubgroup) → ℤ, (∑ i, c i • b i) = 0 → c = 0) := by
  have bound := minimum_of_polarized_order L starClosed hm hcard μ hrank hcap
    unit first minima embed norm discrete point polar
  have small : μ (finrank ℤ L.toAddSubgroup) ≤ (shortCap m C : ℝ) := by
    apply bound.trans
    unfold shortCap
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  let j : L →+ R := L.subtype.toAddMonoidHom
  have eq : j.range = L.toAddSubgroup := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨E⟩ := finite_coords L.toAddSubgroup (n := finrank ℤ L.toAddSubgroup) rfl
  obtain ⟨b,short,full,ind⟩ := RankTables.short_frame j (μ (finrank ℤ L.toAddSubgroup))
    (r := finrank ℤ L.toAddSubgroup) (by rw [eq]; exact attained)
    E.symm
  exact ⟨b,fun i => (short i).trans small,full,ind⟩

end Q473Plus.Effect.Coleman

