import Q484.HeightGrid.MarkStationMap

namespace Q484.HeightGrid
open Q484.Tensor
variable {F K X Y Z L W T V : Type}
    [Field F] [NormedField K] [IsUltrametricDist K]
    [Fintype X] [DecidableEq X] [Fintype T]

private theorem station_product_bound (A : Matrix Y X K) (B : Matrix X Z K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b)
    (i : Y) (j : Z) : ‖(A * B) i j‖ ≤ a * b := by
  rw [Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb)
  intro k _
  rw [norm_mul]
  exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ha

theorem station_sandwich_error (out : Matrix Y X K) (input : Matrix X Z K)
    (A B : Matrix X X K) {O I ε : ℝ} (ho : 0 ≤ O) (hi : 0 ≤ I) (he : 0 ≤ ε)
    (hout : ∀ i j, ‖out i j‖ ≤ O) (hin : ∀ i j, ‖input i j‖ ≤ I)
    (herr : ∀ i j, ‖A i j - B i j‖ ≤ ε) (i : Y) (j : Z) :
    ‖(out * (A * input)) i j - (out * (B * input)) i j‖ ≤ O * (ε * I) := by
  have h := station_product_bound out ((A-B) * input) ho (mul_nonneg he hi) hout
    (station_product_bound (A-B) input he hi herr hin) i j
  rwa [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply] at h

theorem slice_word_error (ops approx : L → Matrix X X K) (words : W → List L)
    (out : Matrix Y X K) (input : Matrix X Y K) (d : K)
    {O I ε : ℝ} (ho : 0 ≤ O) (hi : 0 ≤ I) (he : 0 ≤ ε)
    (hout : ∀ i j, ‖out i j‖ ≤ O) (hin : ∀ i j, ‖input i j‖ ≤ I)
    (herr : ∀ w i j, ‖((words w).map ops).prod i j - ((words w).map approx).prod i j‖ ≤ ε)
    (i : W × Y) (j : Y) :
    ‖(d • sliceMatrix ops words out input) i j -
      (d • sliceMatrix approx words out input) i j‖ ≤ ‖d‖ * (O * (ε * I)) := by
  simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (station_sandwich_error out input _ _ ho hi he hout hin (herr i.1) i.2 j) (norm_nonneg _)

theorem station_map_error
    (places : Finset V) (K : ↥places → Type) [∀ v, NormedField (K v)]
    [∀ v, IsUltrametricDist (K v)] (σ : ∀ v, F →+* K v) (d : F)
    (ops : L → Matrix X X F) (out : ∀ v, T → Matrix Y X (K v))
    (input : Matrix X Y F) (weights : ∀ v, T → K v)
    (left : Matrix Y X F)
    (hleft : ∀ v, (d • left).map (σ v) = ∑ t, weights v t • out v t)
    (words : W → List L) (approx : ∀ v, W → Matrix X X (K v))
    {O I D ε : ℝ} (ho : 0 ≤ O) (hi : 0 ≤ I) (hd : 0 ≤ D) (he : 0 ≤ ε)
    (hout : ∀ v t i j, ‖out v t i j‖ ≤ O) (hin : ∀ v i j, ‖σ v (input i j)‖ ≤ I)
    (hw : ∀ v t, ‖weights v t‖ ≤ D)
    (herr : ∀ v w i j, ‖((words w).map (fun l => (ops l).map (σ v))).prod i j -
      approx v w i j‖ ≤ ε)
    (v : ↥places) (i : W × Y) (j : Y) :
    ‖σ v ((d • sliceMatrix ops words left input) i j) -
      ∑ t, (out v t * (approx v i.1 * input.map (σ v))) i.2 j * weights v t‖ ≤
        D * (O * (ε * I)) := by
  have hscale : d • sliceMatrix ops words left input = sliceMatrix ops words (d • left) input := by
    ext i j : 1
    simp only [sliceMatrix, Matrix.of_apply, Matrix.smul_apply, Matrix.smul_mul]
  rw [hscale]
  change ‖((sliceMatrix ops words (d • left) input).map (σ v)) i j - _‖ ≤ _
  rw [sliceMatrix_map, hleft]
  simp only [sliceMatrix, Matrix.of_apply, Matrix.sum_mul, Matrix.sum_apply, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro t _
  rw [mul_comm _ (weights v t), ← mul_sub, norm_mul]
  exact mul_le_mul (hw v t)
    (station_sandwich_error (out v t) (input.map (σ v)) _ _ ho hi he
      (hout v t) (hin v) (herr v i.1) i.2 j) (norm_nonneg _) hd

theorem slice_word_map_error (σ : F →+* K)
    (ops approx : L → Matrix X X F) (words : W → List L)
    (out : Matrix Y X F) (input : Matrix X Y F) (d : F)
    {O I ε : ℝ} (ho : 0 ≤ O) (hi : 0 ≤ I) (he : 0 ≤ ε)
    (hout : ∀ i j, ‖σ (out i j)‖ ≤ O) (hin : ∀ i j, ‖σ (input i j)‖ ≤ I)
    (herr : ∀ w i j, ‖σ (((words w).map ops).prod i j) -
      σ (((words w).map approx).prod i j)‖ ≤ ε)
    (i : W × Y) (j : Y) :
    ‖σ ((d • sliceMatrix ops words out input) i j) -
      σ ((d • sliceMatrix approx words out input) i j)‖ ≤ ‖σ d‖ * (O * (ε * I)) := by
  have prod_map (A : L → Matrix X X F) (w : W) :
      ((words w).map A).prod.map σ = ((words w).map fun l => (A l).map σ).prod := by
    have h := sliceMatrix_map σ A words (1 : Matrix X X F) (1 : Matrix X X F)
    have hid : (1 : Matrix X X F).map σ = 1 := by
      ext m n : 1
      by_cases hm : m = n <;> simp [Matrix.one_apply, hm]
    rw [hid] at h
    ext m n : 1
    simpa only [sliceMatrix, Matrix.map_apply, Matrix.of_apply, Matrix.mul_one, Matrix.one_mul]
      using congrArg (fun B => B (w,m) n) h
  have hlocal (w : W) (m n : X) :
      ‖((words w).map (fun l => (ops l).map σ)).prod m n -
        ((words w).map (fun l => (approx l).map σ)).prod m n‖ ≤ ε := by
    rw [← prod_map ops w, ← prod_map approx w]
    exact herr w m n
  have H := slice_word_error _ _ words (out.map σ) (input.map σ) (σ d)
    ho hi he hout hin hlocal i j
  rw [← sliceMatrix_map, ← sliceMatrix_map] at H
  simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, map_mul] using H


end Q484.HeightGrid
