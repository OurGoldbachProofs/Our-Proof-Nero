import Q484.Upper.Chain
import Q484.Smooth.KSlice
import Q484.Compression.ProductMatrix

namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Spectral

variable {K L S X : Type} [Field K] [Fintype X] [DecidableEq X] {s d : ℕ}

noncomputable def fieldStation (U : L → Matrix X X K) (terms : List (K × List L)) :=
  (terms.map fun c => c.1 • (c.2.map U).prod).sum

theorem fieldStation_map (σ : K →+* ℂ) (U : L → Matrix X X K)
    (terms : List (K × List L)) :
    (fieldStation U terms).map σ =
      station (fun l => (U l).map σ) (terms.map fun c => (σ c.1, c.2)) := by
  have prod (w : List L) : (w.map U).prod.map σ =
      (w.map fun l => (U l).map σ).prod := by
    induction w with
    | nil =>
      ext i j : 1
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    | cons l w ih =>
      simp only [List.map_cons, List.prod_cons, ← ih]
      ext i j : 1
      simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  induction terms with
  | nil =>
    ext i j : 1
    simp [fieldStation, station]
  | cons c terms ih =>
    unfold fieldStation station at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [← ih, ← prod c.2]
    ext i j : 1
    simp [Matrix.smul_apply]

noncomputable def fieldArray (U : L → Matrix X X K)
    (terms : S → List (K × List L)) (corr : S → Matrix X X K)
    (word : (Fin s → Fin 2) → List S) (out : Matrix (ChainEnd s d) X K)
    (input : Matrix X (ChainEnd s d) K) : Entry s d → K :=
  sliceK ((fun a => fieldStation U (terms a)) + corr) word out input ∘ sliceIndex s d

theorem fieldArray_map (σ : K →+* ℂ) (U : L → Matrix X X K)
    (terms : S → List (K × List L)) (corr : S → Matrix X X K)
    (word : (Fin s → Fin 2) → List S) (out : Matrix (ChainEnd s d) X K)
    (input : Matrix X (ChainEnd s d) K) (j : Entry s d) :
    σ (fieldArray U terms corr word out input j) =
      orbitSlice (fun a => station (fun l => (U l).map σ)
        ((terms a).map fun c => (σ c.1, c.2)) + (corr a).map σ)
        word (out.map σ) (input.map σ) j := by
  simp only [fieldArray, Function.comp_apply, sliceK_map_add, fieldStation_map, orbitSlice]

variable {J : Type} [Fintype J] [DecidableEq J] {Y : J → Type}
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]

noncomputable def fieldProduct (M : ∀ j, Matrix (Y j) (Y j) K) :
    Matrix (∀ j, Y j) (∀ j, Y j) K :=
  Matrix.of fun x y => ∏ j, M j (x j) (y j)

theorem fieldProduct_map (σ : K →+* ℂ) (M : ∀ j, Matrix (Y j) (Y j) K) :
    (fieldProduct M).map σ = piMatrix (fun j => (M j).map σ) := by
  ext x y : 1
  simp only [fieldProduct, Matrix.map_apply, Matrix.of_apply, map_prod, piMatrix_apply]

theorem fieldProductArray_map (σ : K →+* ℂ) (U : L → ∀ j, Matrix (Y j) (Y j) K)
    (terms : S → List (K × List L)) (word : (Fin s → Fin 2) → List S)
    (out : Matrix (ChainEnd s d) (∀ j, Y j) K)
    (input : Matrix (∀ j, Y j) (ChainEnd s d) K) (k : Entry s d) :
    σ (fieldArray (fun l => fieldProduct (U l)) terms 0 word out input k) =
      orbitSlice (fun a => station (fun l => piMatrix (fun j => (U l j).map σ))
        ((terms a).map fun c => (σ c.1, c.2)))
        word (out.map σ) (input.map σ) k := by
  have hzero : (0 : Matrix (∀ j, Y j) (∀ j, Y j) K).map σ = 0 := by
    ext i j : 1
    simp
  simp only [fieldArray_map, fieldProduct_map, Pi.zero_apply, hzero, add_zero]

end Q484.Upper
