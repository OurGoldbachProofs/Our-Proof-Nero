import Q473Plus.Effect.MetricEmbedding

namespace Q473Plus.Effect.RankTables
variable {r k : ℕ} {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]

def euclideanCoordinates (E : L ≃+ (Fin r → ℤ)) : L →+ EuclideanSpace ℝ (Fin r) where
  toFun x := WithLp.toLp 2 fun l => (E x l : ℝ)
  map_zero' := by ext l; simp [PiLp.toLp_apply]
  map_add' x y := by ext l; simp [PiLp.toLp_apply]

theorem euclideanCoordinates_inj (E : L ≃+ (Fin r → ℤ)) :
    Function.Injective (euclideanCoordinates E) := by
  intro x y h
  apply E.injective
  funext i
  have hi : (E x i : ℝ) = (E y i : ℝ) :=
    congrArg (fun z : EuclideanSpace ℝ (Fin r) => z i) h
  exact_mod_cast hi

theorem metric_finite (b : Fin k → R) (E : L ≃+ (Fin r → ℤ))
    (expansion : ∀ a : R, ∃ c : Fin k → ℤ, a = ∑ i, c i • b i) (C : ℝ) :
    {x : L | ‖metricEmbedding b (euclideanCoordinates E) x‖ ≤ C}.Finite := by
  let f : L → Fin k → Fin r → ℤ := fun x i => E (b i • x)
  have inj : Function.Injective f := by
    intro x y h
    apply metric_injective b _ (euclideanCoordinates_inj E) expansion
    ext i t
    change (f x i t : ℝ) = (f y i t : ℝ)
    rw [h]
  obtain ⟨n,hn⟩ := exists_nat_gt C
  let upper : Fin k → Fin r → ℤ := fun _ _ => n
  refine ((Set.finite_Icc (-upper) upper).preimage inj.injOn).subset ?_
  intro x hx
  change ‖metricEmbedding b (euclideanCoordinates E) x‖ ≤ C at hx
  have bound (i : Fin k) (t : Fin r) : |f x i t| ≤ (n : ℤ) := by
    have h : |(f x i t : ℝ)| ≤ (n : ℝ) := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (euclideanCoordinates E (b i • x)) t).trans
        ((PiLp.norm_apply_le (metricEmbedding b (euclideanCoordinates E) x) i).trans
          (hx.trans hn.le))
    exact_mod_cast h
  exact ⟨fun i t => (abs_le.mp (bound i t)).1, fun i t => (abs_le.mp (bound i t)).2⟩

end Q473Plus.Effect.RankTables
