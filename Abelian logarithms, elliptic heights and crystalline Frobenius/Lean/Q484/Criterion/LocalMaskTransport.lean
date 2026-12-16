import Q484.Criterion.MaskTransport

namespace Q484.Criterion
open Real Polynomial Q484.Spectral Matrix
open scoped Classical

variable {s d t A r : ℕ} {I H : Type} [Fintype I] [Fintype H]
  [DecidableEq I] [DecidableEq H]


def maskedBlocks {σ : Type} (I : Type) [DecidableEq I] (zero : σ)
    (c : Fin A → Matrix H H σ) :
    Matrix (Fin A × (I × H)) (Fin A × (I × H)) σ :=
  Matrix.of fun x y => if x.1 = y.1 then
    if x.2.1 = y.2.1 then c x.1 x.2.2 y.2.2 else zero else zero

theorem maskedBlocks_map {σ : Type} (I : Type) [DecidableEq I] (zero : σ)
    (c : Fin A → Matrix H H σ) (z : σ → ℂ) (hz : z zero = 0) :
    (maskedBlocks I zero c).map z =
      assignedBlocks (repeatedInput I (fun i => (c i).map z)) := by
  ext x y
  by_cases h : x.1 = y.1
  · by_cases he : x.2.1 = y.2.1 <;>
      simp [maskedBlocks, assignedBlocks, repeatedInput, Matrix.kronecker_apply,
        Matrix.one_apply, h, he, hz]
  · simp [maskedBlocks, assignedBlocks, h, hz]

def chainLetter (w : Fin s → Fin 2) (j : ℕ) : Fin 2 :=
  if hj : j < s then w ⟨j,hj⟩ else 0

@[simp] theorem chainLetter_fin (w : Fin s → Fin 2) (i : Fin s) :
    chainLetter w i.val = w i := by simp [chainLetter]

set_option maxHeartbeats 1200000 in
theorem localMaskTransport {ρ : ℕ} {σ : Type} (z : σ → ℂ) (hr : 0 < r) (a base : ℝ) (ha : 0 < a) (hb : 0 ≤ base)
    (φ : ((∀ i, siteBasis s d t i) → ℂ) → ℝ) (hn : ∀ T, 0 ≤ φ T)
    (χ : ∀ n : ℕ, ((∀ i, Fin n → siteBasis s d t i) → ℂ) → ℝ)
    (ψ : ∀ n : ℕ, ((∀ i, Fin (n * (t*s*((r-1)^2)) + 1) × (Fin n → siteBasis s d t i)) → ℂ) → ℝ)
    (mult : ∀ n T, χ n (sitePower n T) = (φ T) ^ n)
    (mono : ∀ n (A : ∀ i, Matrix (Fin n → siteBasis s d t i)
      (Fin (n * (t*s*((r-1)^2)) + 1) × (Fin n → siteBasis s d t i)) ℂ) V, χ n (contractSites A V) ≤ ψ n V)
    (add : ∀ n U, ψ n (blockTensor U) = ∑ j, χ n (U j))
    (nonneg : ∀ n T, 0 ≤ χ n T)
    (scalar : ∀ n (c : ℂ) T, χ n (c • T) ≤ χ n T)
    (zero : σ) (hz : z zero = 0)
    (c : ℕ → Fin 2 → Fin A → Matrix H H σ)
    (P : ℕ → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) σ)
    (Q : ℕ → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) σ)
    (R : Matrix (Fin A × (I × H)) (EndIndex s d) σ)
    (L : Matrix (EndIndex s d) (Fin A × (I × H)) σ)
    (bound : ∀ (U : (Fin s → Fin 2) → ℕ →
        Matrix (Fin (packingBound A r s) × H) (Fin (packingBound A r s) × H) ℂ)
      (D : (Fin s → Fin 2) → ℕ → Matrix (gaugeRepeatState I H A r s) (gaugeRepeatState I H A r s) ℂ)
      (R' : Matrix (gaugeRepeatState I H A r s) (EndIndex s d) ℂ)
      (L' : Matrix (EndIndex s d) (gaugeRepeatState I H A r s) ℂ),
      (∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
        U w i.val = U w' i.val ∧ D w i.val = D w' i.val) →
      (∀ w (i : Fin s), (D w i.val).rank ≤ ρ) →
      φ (chainOutput (fun w j => Matrix.kronecker (1 : Matrix (Fin r × I) (Fin r × I) ℂ)
        (U w j) + D w j) R' L') ≤ exp (base * log 2 / a)) :
    φ (chainOutput (fun w j => (maskedBlocks I zero (c j (chainLetter w j))).map z +
      (P j (chainLetter w j)).map z * (Q j (chainLetter w j)).map z)
      (R.map z) (L.map z)) ≤ exp (base * log 2 / a) := by
  refine maskTransport z hr a base ha hb φ hn χ ψ mult mono add nonneg scalar
    (fun w j i => (c j (chainLetter w j) i).map z)
    (fun w j => maskedBlocks I zero (c j (chainLetter w j)))
    (fun w j => P j (chainLetter w j)) (fun w j => Q j (chainLetter w j)) R L
    (fun w j => maskedBlocks_map I zero _ z hz) ?_ bound
  intro i w w' h
  simp [h]

end Q484.Criterion
