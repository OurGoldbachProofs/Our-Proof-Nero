import Q473Plus.Lie.GramIndex

namespace Q473Plus.Lie.Nearby
open Matrix

variable {I V L : Type} [Fintype I] [DecidableEq I] [CommRing V]
    [AddCommGroup L] [Module V L]
    (T : Matrix I I V) (x y : I → L) (hx : ∀ j, x j = ∑ i, T i j • y i)

include hx in
theorem gram_change (B : L →ₗ[V] L →ₗ[V] V) :
    Matrix.of (fun i j => B (x i) (x j)) =
      Tᵀ * Matrix.of (fun i j => B (y i) (y j)) * T := by
  apply Matrix.ext
  intro i j
  rw [Matrix.of_apply,hx i,map_sum,LinearMap.sum_apply]
  simp only [Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,hx,
    map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

include hx in
theorem det_generator (i : I) : T.det • y i ∈ Submodule.span V (Set.range x) := by
  let e : I → V := Pi.single i 1
  have h : ∃ w : I → V, T *ᵥ w = T.det • e := by
    refine ⟨T.adjugate *ᵥ e,?_⟩
    rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]
  obtain ⟨w,hw⟩ := h
  have eq : (∑ j, w j • x j) = T.det • y i := by
    calc
      _ = ∑ k, (T *ᵥ w) k • y k := by
        simp only [hx,Finset.smul_sum,smul_smul,Matrix.mulVec,dotProduct,Finset.sum_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_comm]
      _ = _ := by
        rw [hw,Finset.sum_eq_single i]
        · simp [e]
        · intro k _ hk
          simp [e,Pi.single_apply,hk,Ne.symm hk]
        · simp
  rw [← eq]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

include hx in
theorem det_lattice {z : L} (hz : z ∈ Submodule.span V (Set.range y)) :
    T.det • z ∈ Submodule.span V (Set.range x) := by
  induction hz using Submodule.span_induction with
  | mem z h =>
    obtain ⟨i,rfl⟩ := h
    exact det_generator T x y hx i
  | zero => simp
  | add a b _ _ ha hb =>
    rw [smul_add]
    exact Submodule.add_mem _ ha hb
  | smul a z _ h =>
    rw [smul_comm T.det a z]
    exact Submodule.smul_mem _ _ h

include hx in
theorem gram_lattice (B : L →ₗ[V] L →ₗ[V] V) (p : V) (a : ℕ)
    (hd : (Matrix.of (fun i j => B (x i) (x j))).det ∣ p^a) :
    T.det^2 ∣ p^a ∧ ∀ z ∈ Submodule.span V (Set.range y),
      T.det • z ∈ Submodule.span V (Set.range x) := by
  exact ⟨(gram_index T _ _ p a (gram_change T x y hx B) hd).1,
    fun _ hz => det_lattice T x y hx hz⟩

end Q473Plus.Lie.Nearby
