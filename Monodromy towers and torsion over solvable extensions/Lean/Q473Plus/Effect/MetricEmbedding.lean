import Q473Plus.Effect.RegularMetric

namespace Q473Plus.Effect.RankTables
variable {k : ℕ} {R L V : Type*} [Ring R] [AddCommGroup L] [Module R L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

def metricEmbedding (b : Fin k → R) (e : L →+ V) : L →+ MetricSpaceOf k V where
  toFun x := WithLp.toLp 2 fun i => e (b i • x)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [smul_add]

theorem metric_injective (b : Fin k → R) (e : L →+ V)
    (inj : Function.Injective e)
    (expansion : ∀ a : R, ∃ c : Fin k → ℤ, a = ∑ i, c i • b i) :
    Function.Injective (metricEmbedding b e) := by
  intro x y h
  have eq (i : Fin k) : b i • x = b i • y :=
    inj (congrArg (fun z : MetricSpaceOf k V => z i) h)
  obtain ⟨u,hu⟩ := expansion 1
  calc
    x = (1 : R) • x := (one_smul _ _).symm
    _ = (1 : R) • y := by
      rw [hu,Finset.sum_smul,Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_assoc,smul_assoc,eq]
    _ = y := one_smul _ _

theorem metric_compat (b : Fin k → R) (e : L →+ V)
    (c : Fin k → Fin k → Fin k → ℤ)
    (mult : ∀ i t, b i * b t = ∑ l, c i l t • b l)
    (t : Fin k) (x : L) :
    metricEmbedding b e (b t • x) = metricAction c t (metricEmbedding b e x) := by
  ext i
  change e (b i • b t • x) = ∑ l, (c i l t : ℝ) • e (b l • x)
  rw [← mul_smul,mult,Finset.sum_smul,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [smul_assoc,map_zsmul,Int.cast_smul_eq_zsmul]

end Q473Plus.Effect.RankTables
