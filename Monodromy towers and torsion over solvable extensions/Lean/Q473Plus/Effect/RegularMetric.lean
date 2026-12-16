import Q473Plus.Effect.MinimaBranch

namespace Q473Plus.Effect.RankTables
variable {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev MetricSpaceOf (k : ℕ) (V : Type*) := PiLp 2 (fun _ : Fin k => V)

def tableBound (c : Fin k → Fin k → Fin k → ℤ) : ℕ :=
  (∑ i, ∑ t, ∑ l, (c i t l).natAbs) + 2

theorem metric_norm (x : MetricSpaceOf k V) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  let y : Fin k → MetricSpaceOf k V := fun i => PiLp.single 2 i (x i)
  have h : (∑ i, y i) = x := by
    ext i
    change (PiLp.projₗ 2 (fun _ : Fin k => V) i : MetricSpaceOf k V →ₗ[ℝ] V)
      (∑ t, y t) = x i
    rw [map_sum, Finset.sum_eq_single i]
    · exact PiLp.single_eq_same (β := fun _ : Fin k => V) 2 i (x i)
    · intro l _ hl
      exact PiLp.single_eq_of_ne (β := fun _ : Fin k => V) 2 (Ne.symm hl) (x l)
    · simp
  calc
    ‖x‖ = ‖∑ i, y i‖ := congrArg norm h.symm
    _ ≤ ∑ i, ‖y i‖ := norm_sum_le _ _
    _ = _ := by simp [y,PiLp.norm_single]

def metricAction (c : Fin k → Fin k → Fin k → ℤ) (t : Fin k) :
    MetricSpaceOf k V →ₗ[ℝ] MetricSpaceOf k V where
  toFun x := WithLp.toLp 2 fun i => ∑ l, (c i l t : ℝ) • x l
  map_add' x y := by ext i; simp [smul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    ext i
    simp only [PiLp.toLp_apply, PiLp.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem metric_bound (c : Fin k → Fin k → Fin k → ℤ) (t : Fin k)
    (x : MetricSpaceOf k V) : ‖metricAction c t x‖ ≤ tableBound c * ‖x‖ := by
  have ht : (∑ i, ∑ l, (c i l t).natAbs) ≤ tableBound c := by
    refine le_trans ?_ (Nat.le_add_right _ 2)
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ =>
      Finset.single_le_sum (f := fun u => (c i l u).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  apply le_trans (metric_norm _)
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (norm_nonneg x))
  simp only [Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  change ‖∑ l, (c i l t : ℝ) • x l‖ ≤ _
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro l _
  rw [norm_smul,Real.norm_eq_abs,Nat.cast_natAbs,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x l) (abs_nonneg _)

end Q473Plus.Effect.RankTables

