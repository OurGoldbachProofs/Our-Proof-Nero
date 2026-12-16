import Q473Plus.Effect.GapMinimum
import Q473Plus.Effect.MinimaVolume

namespace Q473Plus.Effect.RankTables
open Matrix
variable {R L V : Type*} [Ring R] [AddCommGroup L] [Module R L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {r k : ℕ}

theorem branch_of_minima (coord : L ≃+ (Fin r → ℤ))
    (b : Fin k → R) (expansion : ∀ a : R, ∃ c : Fin k → ℤ, a = ∑ i, c i • b i)
    (j : L →+ V) (A : Fin k → V →ₗ[ℝ] V)
    (compat : ∀ i x, j (b i • x) = A i (j x))
    (M : ℕ) (op : ∀ i x, ‖A i (j x)‖ ≤ M * ‖j x‖)
    (v : Fin r → L) (μ : ℕ → ℝ) (mono : Monotone μ)
    (positive : ∀ i < r, 0 < μ i)
    (length : ∀ l, ‖j (v l)‖ = μ l.val)
    (outside : ∀ l, j (v l) ∉ Submodule.span ℝ (j '' (v '' Set.Iio l)))
    (least : ∀ l x, j x ∉ Submodule.span ℝ (j '' (v '' Set.Iio l)) → μ l.val ≤ ‖j x‖)
    (P : Matrix (Fin r) (Fin r) ℤ) (hd : P.det ≠ 0)
    (columns : ∀ t, (fun i => P i t) = coord (v t))
    (B : Actions k r) (hB : ∀ i x, coord (b i • x) = B i *ᵥ coord x)
    (volume : ℝ) (hv : 0 < volume)
    (had : ∀ D : Matrix (Fin r) (Fin r) ℤ,
      |(D.det : ℝ)| * volume ≤ ∏ t, ‖j (coord.symm (fun l => D l t))‖)
    (minkowski : (∏ i : Fin r, μ i.val) ≤ (r : ℝ)^r * volume) :
    Nonempty (MinimaData b M r L) ∨ Nonempty (SplitData R r L) := by
  by_cases small : ∀ i, i+1 < r → μ (i+1) ≤ M * μ i
  · left
    refine minima_volume b coord P hd B hB M μ positive mono small volume hv
      (fun z => ‖j (coord.symm z)‖) (fun _ => norm_nonneg _) ?_ had ?_ minkowski
    · intro t
      rw [columns,coord.symm_apply_apply,length]
    · intro i t
      have e : (fun l => (B i * P) l t) = B i *ᵥ (fun l => P l t) := rfl
      rw [e,columns,← hB,coord.symm_apply_apply,coord.symm_apply_apply,compat]
      exact op i _
  · right
    push Not at small
    obtain ⟨i,hi,hgap⟩ := small
    exact split_at_gap coord b expansion j A compat M op v μ mono length outside least i hi hgap

end Q473Plus.Effect.RankTables
