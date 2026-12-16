import Q484.Rank.InfiniteDescent
import Q484.Rank.MatrixHull

namespace Q484.Rank
open Submodule

theorem matrixHull_annihilator_iff (k : Type*) [Field k] {E ι : Type*}
    [Field E] [Algebra k E] [Fintype ι] (x : ι → E) (a : ι → k) :
    (∀ v ∈ matrixHull k x, ∑ i, a i * v i = 0) ↔
      ∑ i, algebraMap k E (a i) * x i = 0 := by
  refine ⟨fun h => ?_, fun h v hv => (matrixHull_mem k x v).mp hv a h⟩
  by_contra hn
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hn
  have he (b : ι → k) :
      φ (∑ i, algebraMap k E (b i) * x i) = ∑ i, b i * φ (x i) := by
    simp only [← Algebra.smul_def, map_sum, map_smul, smul_eq_mul]
  apply hφ
  rw [he]
  apply h (fun i => φ (x i))
  apply (matrixHull_mem k x _).mpr
  intro b hb
  rw [← he, hb, map_zero]

variable (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    {E ι : Type*} [Field E] [CharZero E] [Algebra K E] [Fintype ι]

private theorem rational_span_test (V : Submodule K (ι → K))
    (stable : ∀ (σ : K ≃ₐ[ℚ] K) (v : ι → K), v ∈ V → σ ∘ v ∈ V)
    (q : ι → ℚ) :
    algebraMap ℚ K ∘ q ∈ V ↔
      ∀ a : ι → ℚ, (∀ v ∈ V, ∑ i, algebraMap ℚ K (a i) * v i = 0) →
        ∑ i, a i * q i = 0 := by
  classical
  constructor
  · intro h a ha
    apply (algebraMap ℚ K).injective
    simpa only [map_sum, map_mul, map_zero, Function.comp_apply] using ha _ h
  intro h
  by_contra hn
  have hn' : V.mkQ (algebraMap ℚ K ∘ q) ≠ 0 := by
    rwa [ne_eq, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K hn'
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero ℚ hφ
  let a : ι → ℚ := fun i => ψ (φ (V.mkQ (Pi.single i 1)))
  have he (b : ι → ℚ) :
      ψ (φ (V.mkQ (algebraMap ℚ K ∘ b))) = ∑ i, a i * b i := by
    have hb : algebraMap ℚ K ∘ b =
        ∑ i, algebraMap ℚ K (b i) • (Pi.single i 1 : ι → K) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hb, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_smul, smul_eq_mul, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  apply hψ
  rw [he]
  apply h
  intro v hv
  rw [stable_space_descent_infinite V stable] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨hv, b, rfl⟩ := hv
    have hz : V.mkQ (algebraMap ℚ K ∘ b) = 0 := by
      rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
    simpa only [Function.comp_apply, map_mul, map_sum, hz, map_zero] using
      congrArg (algebraMap ℚ K) (he b).symm
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul c x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (algebraMap ℚ K _) c,
      ← Finset.mul_sum, hx, mul_zero]

theorem conjugateSpan_matrixHull (x : ι → E) :
    conjugateSpan (matrixHull K x) =
      span K ((fun v : ι → ℚ => algebraMap ℚ K ∘ v) '' (matrixHull ℚ x : Set (ι → ℚ))) := by
  have he (q : ι → ℚ) :
      algebraMap ℚ K ∘ q ∈ conjugateSpan (matrixHull K x) ↔ q ∈ matrixHull ℚ x := by
    rw [rational_span_test K _ (conjugateSpan_stable _), matrixHull_mem]
    simp only [rational_annihilator_iff, matrixHull_annihilator_iff, ← IsScalarTower.algebraMap_apply ℚ K E]
  rw [stable_space_descent_infinite _ (conjugateSpan_stable _)]
  congr 1
  ext v
  constructor
  · rintro ⟨hv, q, rfl⟩
    exact ⟨q, (he q).mp hv, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(he q).mpr hq, q, rfl⟩

end Q484.Rank
