import Q484.Tensor.SliceMatrix
import Q484.Compression.Model
import Q484.Spectral.ReindexGauge

namespace Q484.CompareFull
open Q484.Tensor Q484.Compression Q484.Spectral

variable {X Y L S F W E : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Field F] (f : Y ≃ X)

private theorem physicalProduct (A : L → Matrix X X ℂ) (w : List L) :
    (w.map A).prod.submatrix f f =
      (w.map fun l => (A l).submatrix f f).prod := by
  induction w with
  | nil =>
    ext i j : 1
    simp [Matrix.one_apply]
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, gaugeSubmatrixMul f f f, ih]
    rfl

theorem physicalReindex (A : S → Matrix X X ℂ) (words : W → List S)
    (out : Matrix E X ℂ) (input : Matrix X E ℂ) :
    sliceMatrix A words out input =
      sliceMatrix (fun s => (A s).submatrix f f) words
        (out.submatrix id f) (input.submatrix f id) := by
  ext i j : 1
  change (out * (((words i.1).map A).prod * input)).submatrix id id i.2 j = _
  rw [gaugeSubmatrixMul id f id, gaugeSubmatrixMul f f id, physicalProduct]
  rfl

private theorem physicalMapProduct (τ : F →+* ℂ) (A : L → Matrix X X F) (w : List L) :
    (w.map A).prod.map τ = (w.map fun l => (A l).map τ).prod := by
  induction w with
  | nil =>
    ext i j : 1
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, ← ih]
    ext i j : 1
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

set_option maxHeartbeats 1400000 in
/-- Transport all letter products, coefficients, corrections and endpoints
through the same embedding and the same change of labels. -/
theorem physicalRead (τ : F →+* ℂ) (letters : L → Matrix X X F)
    (indices : Finset ℕ) (coeff : S → ℕ → F) (digits : S → ℕ → List L)
    (corr : S → Matrix X X F) (out : Matrix E X F) (input : Matrix X E F)
    (words : W → List S) {cap initial R : ℝ} {r : ℕ}
    (ht : (indices.card : ℝ) ≤ 3 * R)
    (hlen : ∀ t k, k ∈ indices → (digits t k).length ≤ r)
    (hw : ∀ t k, k ∈ indices → ‖τ (coeff t k)‖ ≤ cap)
    (hc : ∀ t x y, ‖τ (corr t x y)‖ ≤ cap)
    (ho : ∀ x y, ‖τ (out x y)‖ ≤ cap) (hi : ∀ x y, ‖τ (input x y)‖ ≤ cap)
    (hZ : ∀ l x y, ‖τ (letters l x y)‖ ≤ cap)
    (hr : ∀ t, (((corr t).map τ).rank : ℝ) ≤ initial * Fintype.card X) :
    let Z := fun l => ((letters l).map τ).submatrix f f
    let ops := (fun t => ∑ k ∈ indices, coeff t k • ((digits t k).map letters).prod) + corr
    ∃ (terms : S → List (ℂ × List L)) (C : S → Matrix Y Y ℂ)
      (O : Matrix E Y ℂ) (I : Matrix Y E ℂ),
      (sliceMatrix ops words out input).map τ =
        sliceMatrix (fun t => station Z (terms t) + C t) words O I ∧
      (∀ t, ((terms t).length : ℝ) ≤ 3 * R) ∧
      (∀ t, ∀ w ∈ terms t, w.2.length ≤ r) ∧
      (∀ t, ∀ w ∈ terms t, ‖w.1‖ ≤ cap) ∧
      (∀ t x y, ‖C t x y‖ ≤ cap) ∧
      (∀ x y, ‖O x y‖ ≤ cap) ∧ (∀ x y, ‖I x y‖ ≤ cap) ∧
      (∀ l x y, ‖Z l x y‖ ≤ cap) ∧
      (∀ t, ((C t).rank : ℝ) ≤ initial * Fintype.card Y) := by
  intro Z ops
  let terms := fun t => indices.toList.map fun k => (τ (coeff t k), digits t k)
  let C := fun t => ((corr t).map τ).submatrix f f
  refine ⟨terms, C, (out.map τ).submatrix id f, (input.map τ).submatrix f id,
    ?_, ?_, ?_, ?_, fun t x y => hc t (f x) (f y), fun x y => ho x (f y),
    fun x y => hi (f x) y, fun l x y => hZ l (f x) (f y), ?_⟩
  · have eq (t : S) : ((ops t).map τ).submatrix f f = station Z (terms t) + C t := by
      have he (k : ℕ) : (((digits t k).map letters).prod.map τ).submatrix f f =
          ((digits t k).map Z).prod := by
        rw [physicalMapProduct, physicalProduct]
      unfold station terms
      rw [List.map_map, Finset.sum_map_toList]
      ext i j : 1
      simp only [ops, C, Pi.add_apply, Matrix.submatrix_apply, Matrix.map_apply,
        Matrix.add_apply, Matrix.sum_apply, map_add, map_sum, Matrix.smul_apply,
        smul_eq_mul, map_mul, Function.comp_apply]
      exact congrArg (fun z => z + τ (corr t (f i) (f j)))
        (Finset.sum_congr rfl fun k _ =>
          congrArg (fun z => τ (coeff t k) * z) (congrArg (fun A => A i j) (he k)))
    rw [sliceMatrix_map, physicalReindex f]
    simp only [eq]
  · intro t
    simpa only [terms, List.length_map, Finset.length_toList] using ht
  · intro t w h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    exact hlen t k (Finset.mem_toList.mp hk)
  · intro t w h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    exact hw t k (Finset.mem_toList.mp hk)
  · intro t
    unfold C
    rw [gaugeRank_reindex, Fintype.card_congr f]
    exact hr t

end Q484.CompareFull
