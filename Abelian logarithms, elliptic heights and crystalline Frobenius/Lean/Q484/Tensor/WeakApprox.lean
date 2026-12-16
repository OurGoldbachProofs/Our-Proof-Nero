import Q484.Tensor.CompletionWeight

namespace Q484.Tensor
open NumberField IsDedekindDomain

theorem finite_diagonal_dense {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (v : ι → HeightOneSpectrum (𝓞 K)) (hv : Function.Injective v) :
    DenseRange (fun x : K => fun i => algebraMap K ((v i).adicCompletion K) x) := by
  let a := fun i => (FinitePlace.mk (v i)).val
  have hn : ∀ i, (a i).IsNontrivial := by
    intro i
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (v i).ne_bot
    refine ⟨algebraMap (𝓞 K) K x, (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hx0, ?_⟩
    exact ((FinitePlace.norm_lt_one_iff_mem K (v i) x).mpr hx).ne
  have hp : Pairwise fun i j => ¬ (a i).IsEquiv (a j) := by
    intro i j hij he
    apply hij
    apply hv
    apply HeightOneSpectrum.ext_iff.mpr
    ext x
    rw [← FinitePlace.norm_lt_one_iff_mem K, ← FinitePlace.norm_lt_one_iff_mem K]
    exact he.lt_one_iff (x := algebraMap (𝓞 K) K x)
  let f := fun i (x : WithAbs (a i)) =>
    algebraMap K ((v i).adicCompletion K) (WithAbs.equiv (a i) x)
  have hd : ∀ i, DenseRange (f i) := by
    intro i
    apply ((v i).denseRange_algebraMap K).mono
    rintro _ ⟨x, rfl⟩
    exact ⟨(WithAbs.equiv (a i)).symm x, rfl⟩
  have hc : ∀ i, Continuous (f i) := by
    intro i
    apply Isometry.continuous
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    unfold f
    rw [← map_sub, ← map_sub]
    rfl
  exact (DenseRange.piMap hd).comp (AbsoluteValue.denseRange_algebraMap_pi hn hp)
    (.piMap hc)

theorem finite_completion_sum_le {K : Type*} [Field K] [NumberField K]
    (B : Type*) [NontriviallyNormedField B] [CompleteSpace B] [Algebra ℚ B]
    {ι : Type*} [Fintype ι] (v : ι → HeightOneSpectrum (𝓞 K)) (hv : Function.Injective v)
    [∀ i, Algebra B ((v i).adicCompletion K)]
    [∀ i, IsScalarTower ℚ B ((v i).adicCompletion K)]
    [∀ i, ContinuousSMul B ((v i).adicCompletion K)]
    [∀ i, Module.Finite B ((v i).adicCompletion K)] :
    (∑ i, Module.finrank B ((v i).adicCompletion K)) ≤ Module.finrank ℚ K :=
  completion_sum_le (B := B) (fun i => (v i).adicCompletion K) (finite_diagonal_dense v hv)

variable (K : Type*) [Field K] [NumberField K] {p : Ideal ℤ} [p.IsMaximal] (hp : p ≠ ⊥)

noncomputable def completionPrime (w : ↥(primesOverFinset p (𝓞 K))) :
    HeightOneSpectrum (𝓞 K) :=
  let hw := (mem_primesOverFinset_iff hp (𝓞 K)).mp w.prop
  ⟨w.val, hw.1, Ideal.ne_bot_of_mem_primesOver hp hw⟩

theorem finite_completion_eq_ef (B : Type*) [NontriviallyNormedField B] [CompleteSpace B]
    [Algebra ℚ B]
    [∀ w, Algebra B ((completionPrime K hp w).adicCompletion K)]
    [∀ w, IsScalarTower ℚ B ((completionPrime K hp w).adicCompletion K)]
    [∀ w, ContinuousSMul B ((completionPrime K hp w).adicCompletion K)]
    [∀ w, Module.Finite B ((completionPrime K hp w).adicCompletion K)]
    (hlower : ∀ w, p.ramificationIdx' w.val * p.inertiaDeg' w.val ≤
      Module.finrank B ((completionPrime K hp w).adicCompletion K))
    (w : ↥(primesOverFinset p (𝓞 K))) :
    Module.finrank B ((completionPrime K hp w).adicCompletion K) =
      p.ramificationIdx' w.val * p.inertiaDeg' w.val := by
  have hinj : Function.Injective (completionPrime K hp) := by
    intro a b h
    exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)
  exact completion_eq_ef K p hp _ (finite_completion_sum_le B (completionPrime K hp) hinj)
    hlower w

end Q484.Tensor
