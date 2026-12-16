import Q473Plus.Effect.Cramer
namespace Q473Plus.Effect.RankTables
open Matrix
variable {r k : ℕ} {L R : Type*} [AddCommGroup L] [Ring R] [Module R L]

theorem minima_volume (b : Fin k → R) (E : L ≃+ (Fin r → ℤ))
    (P : Matrix (Fin r) (Fin r) ℤ) (hd : P.det ≠ 0)
    (A : Actions k r) (hA : ∀ i x, E (b i • x) = A i *ᵥ E x)
    (M : ℕ) (μ : ℕ → ℝ) (positive : ∀ i < r, 0 < μ i)
    (mono : Monotone μ) (small : ∀ i, i + 1 < r → μ (i + 1) ≤ M * μ i)
    (volume : ℝ) (hv : 0 < volume)
    (length : (Fin r → ℤ) → ℝ) (nonneg : ∀ x, 0 ≤ length x)
    (columns : ∀ j : Fin r, length (fun i => P i j) = μ j.val)
    (had : ∀ B : Matrix (Fin r) (Fin r) ℤ,
      |(B.det : ℝ)| * volume ≤ ∏ j, length (fun l => B l j))
    (op : ∀ t j, length (fun i => (A t * P) i j) ≤ M * length (fun i => P i j))
    (minkowski : (∏ i : Fin r, μ i.val) ≤ (r : ℝ)^r * volume) :
    Nonempty (MinimaData b M r L) := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hd)
  refine minima_of_basis b E P ha A hA M μ positive mono small volume _ hv minkowski ?_ ?_
  · have h := had P
    change P.det.natAbs = a + 1 at ha
    rw [← ha, Nat.cast_natAbs,Int.cast_abs]
    simpa only [columns] using h
  · intro t u v
    simpa only [columns] using cramer_volume P (A t) u v M a volume hv length nonneg had (op t)

end Q473Plus.Effect.RankTables


