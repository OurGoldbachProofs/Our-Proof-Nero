import Q473Plus.Effect.MetricDiscrete

namespace Q473Plus.Effect.RankTables
open Module Submodule
variable {r k : ℕ} {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]

def recover (u : Fin k → ℤ) :
    MetricSpaceOf k (EuclideanSpace ℝ (Fin r)) →ₗ[ℝ] (Fin r → ℝ) where
  toFun z t := ∑ i, (u i : ℝ) * z i t
  map_add' x y := by funext t; simp [mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    funext t
    simp only [PiLp.smul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem recover_apply (b : Fin k → R) (E : L ≃+ (Fin r → ℤ))
    (u : Fin k → ℤ) (one : (1 : R) = ∑ i, u i • b i) (x : L) :
    recover u (metricEmbedding b (euclideanCoordinates E) x) = fun t => (E x t : ℝ) := by
  funext t
  change (∑ i, (u i : ℝ) * (E (b i • x) t : ℝ)) = (E x t : ℝ)
  have h : x = ∑ i, u i • (b i • x) := by
    calc
      x = (1 : R) • x := (one_smul _ _).symm
      _ = _ := by rw [one,Finset.sum_smul]; simp only [smul_assoc]
  have e := congrArg (fun z => E z t) h
  simp only [map_sum,Finset.sum_apply,map_zsmul,Pi.smul_apply,zsmul_eq_mul] at e
  exact_mod_cast e.symm

theorem metric_rank (b : Fin k → R) (E : L ≃+ (Fin r → ℤ))
    (expansion : ∀ a : R, ∃ c : Fin k → ℤ, a = ∑ i, c i • b i)
    (v : Fin r → L) (i : Fin r) :
    ∃ x, metricEmbedding b (euclideanCoordinates E) x ∉
      span ℝ (metricEmbedding b (euclideanCoordinates E) '' (v '' Set.Iio i)) := by
  classical
  let j := metricEmbedding b (euclideanCoordinates E)
  obtain ⟨u,hu⟩ := expansion 1
  let w : Fin i.val → Fin r → ℝ := fun l => recover u (j (v ⟨l.val,lt_trans l.isLt i.isLt⟩))
  let W := span ℝ (Set.range w)
  have bound : finrank ℝ W ≤ i.val := by
    exact (finrank_range_le_card (R := ℝ) w).trans (Fintype.card_fin i.val).le
  have sub : span ℝ (j '' (v '' Set.Iio i)) ≤ W.comap (recover u) := by
    apply span_le.mpr
    rintro _ ⟨_,⟨l,hl,rfl⟩,rfl⟩
    exact subset_span (Set.mem_range.mpr ⟨⟨l.val,hl⟩,rfl⟩)
  by_contra! h
  have full : W = ⊤ := by
    apply eq_top_iff.mpr
    intro z _
    have bas (l : Fin r) : Pi.single l (1 : ℝ) ∈ W := by
      have a : recover u (j (E.symm (Pi.single l 1))) ∈ W :=
        sub (h (E.symm (Pi.single l 1)))
      rw [show j = metricEmbedding b (euclideanCoordinates E) from rfl,
        recover_apply b E u hu,E.apply_symm_apply] at a
      convert a using 1
      funext t
      simp [Pi.single_apply]
    have sum : (∑ l, z l • Pi.single l (1 : ℝ)) = z := by
      funext t
      simp [Finset.sum_apply,Pi.single_apply]
    rw [← sum]
    exact W.sum_mem fun l _ => W.smul_mem _ (bas l)
  rw [full] at bound
  have bad : r ≤ i.val := by simpa using bound
  exact i.isLt.not_ge bad

end Q473Plus.Effect.RankTables

