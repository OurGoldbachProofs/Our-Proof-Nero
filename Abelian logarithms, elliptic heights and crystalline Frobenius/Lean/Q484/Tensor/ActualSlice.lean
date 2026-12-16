import Q484.Smooth.GridFromShifts
import Q484.Tensor.WordMap

namespace Q484.Tensor
open Q484.Smooth

variable {K I E S J W : Type*} [Field K] [Fintype I] [DecidableEq I]

theorem actualStation (q : Finset J) (v : J → K) (C : Matrix I I K)
    (A : J → Matrix I I K) :
    (∑ k ∈ q, v k • A k) + C =
      weightedWords q v C (fun k => [k]) A (fun _ => 1) := by
  ext i j : 1
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    weightedWords, Matrix.of_apply, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  exact add_comm _ _

/-- The output endpoint is multiplied on the left, the input on the right.
Each station consists of one actual letter per term and a constant correction. -/
theorem actualSlice (σ : K →+* ℂ) (q : Finset J) (v : S → J → K)
    (A : S → J → Matrix I I K) (C : S → Matrix I I K)
    (words : W → List S) (out : Matrix E I K) (input : Matrix I E K)
    (a : W × E × E) :
    σ (sliceK ((fun t => ∑ k ∈ q, v t k • A t k) + C) words out input a) =
      (out.map σ * ((words a.1).map (fun t =>
        weightedWords q (fun k => σ (v t k)) ((C t).map σ)
          (fun k => [k]) (fun k => (A t k).map σ) (fun _ => 1))).prod *
        input.map σ) a.2.1 a.2.2 := by
  have hs (t : S) : (∑ k ∈ q, v t k • A t k).map σ + (C t).map σ =
      weightedWords q (fun k => σ (v t k)) ((C t).map σ)
        (fun k => [k]) (fun k => (A t k).map σ) (fun _ => 1) := by
    rw [← actualStation]
    ext i j : 1
    simp [Matrix.sum_apply]
  rw [sliceK_map_add]
  unfold Q484.Compression.slice
  simp only [hs]

theorem actualShiftSlice {H m N s : ℕ} (σ : K →+* ℂ) (x : ℝ)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (v : Fin (m*s) × Bool → ℕ → K)
    (Z : Fin (m*s) × Bool → ℤ → Matrix I I K)
    (C : Fin (m*s) × Bool → Matrix I I K)
    (out : Matrix (sliceEndpoint H m N s) I K)
    (input : Matrix I (sliceEndpoint H m N s) K)
    (a : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s) :
    σ (sliceK ((fun t => ∑ k ∈ waveIndices x, v t k • Z t (u t k)) + C)
      word out input a) =
      (out.map σ * ((word a.1).map (fun t =>
        weightedWords (waveIndices x) (fun k => σ (v t k)) ((C t).map σ)
          (fun k => [k]) (fun k => (Z t (u t k)).map σ) (fun _ => 1))).prod *
        input.map σ) a.2.1 a.2.2 :=
  actualSlice σ (waveIndices x) v (fun t k => Z t (u t k)) C word out input a

end Q484.Tensor
