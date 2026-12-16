import Q473Plus.Effect.MetricRank
import Q473Plus.Effect.GreedyKernel
import Q473Plus.Effect.GreedyLengths
import Q473Plus.Effect.CoordinateActions

namespace Q473Plus.Effect.RankTables
open Matrix
variable {r k : ℕ} {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]

/-- Hadamard and Minkowski II on a discrete rank-r subgroup of a Euclidean space,
with the weaker cube constant r^r. The volume is measured in its real span. -/
def EuclideanVolumeEstimate (k r : ℕ) : Prop :=
  ∀ (j : (Fin r → ℤ) →+ MetricSpaceOf k (EuclideanSpace ℝ (Fin r))),
    Function.Injective j → (∀ C : ℝ, {x | ‖j x‖ ≤ C}.Finite) →
    ∀ v : Fin r → (Fin r → ℤ),
    (∀ i, j (v i) ∉ Submodule.span ℝ (j '' (v '' Set.Iio i)) ∧
      ∀ x, j x ∉ Submodule.span ℝ (j '' (v '' Set.Iio i)) → ‖j (v i)‖ ≤ ‖j x‖) →
    ∃ volume : ℝ, 0 < volume ∧
      (∀ D : Matrix (Fin r) (Fin r) ℤ,
        |(D.det : ℝ)| * volume ≤ ∏ t, ‖j (fun l => D l t)‖) ∧
      (∏ t, ‖j (v t)‖) ≤ (r : ℝ)^r * volume

theorem metric_branch (b : Fin k → R)
    (expansion : ∀ a : R, ∃ c : Fin k → ℤ, a = ∑ i, c i • b i)
    (c : Fin k → Fin k → Fin k → ℤ)
    (mult : ∀ i t, b i * b t = ∑ l, c i l t • b l)
    (estimate : EuclideanVolumeEstimate k r) (E : L ≃+ (Fin r → ℤ)) :
    Nonempty (MinimaData b (tableBound c) r L) ∨ Nonempty (SplitData R r L) := by
  let j := metricEmbedding b (euclideanCoordinates E)
  have finite : ∀ C : ℝ, {x | ‖j x‖ ≤ C}.Finite := metric_finite b E expansion
  obtain ⟨v,hv⟩ := greedy_vectors j finite (metric_rank b E expansion)
  obtain ⟨μ,mono,pos,len⟩ := greedy_lengths j v hv
  let J := j.comp E.symm.toAddMonoidHom
  have inj : Function.Injective J :=
    (metric_injective b _ (euclideanCoordinates_inj E) expansion).comp E.symm.injective
  have hf (C : ℝ) : {x | ‖J x‖ ≤ C}.Finite :=
    (finite C).preimage E.symm.injective.injOn
  have eq (i : Fin r) : J '' ((E ∘ v) '' Set.Iio i) = j '' (v '' Set.Iio i) := by
    rw [Set.image_image,Set.image_image]
    simp [J,Function.comp_def]
  obtain ⟨volume,hvol,had,mink⟩ := estimate J inj hf (E ∘ v) (by
    intro i
    rw [eq]
    have e (x : L) : J (E x) = j x := by simp [J]
    rw [Function.comp_apply,e]
    exact ⟨(hv i).1,fun x hx => (hv i).2 (E.symm x) hx⟩)
  let P : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i t => E (v t) i
  have hd : P.det ≠ 0 := by
    intro h
    obtain ⟨z,hz,hker⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := P)).mpr h
    exact hz (greedy_kernel j v (fun i => (hv i).1) E P (fun _ => rfl) z hker)
  obtain ⟨B,hB⟩ := coordinate_actions b E
  refine branch_of_minima E b expansion j (metricAction c)
    (metric_compat b _ c mult) (tableBound c) (fun i x => metric_bound c i (j x))
    v μ mono pos len (fun i => (hv i).1) (fun i x hx => (len i).symm.le.trans ((hv i).2 x hx))
    P hd (fun _ => rfl) B hB volume hvol had ?_
  simpa [Function.comp_def,J,len] using mink

end Q473Plus.Effect.RankTables

