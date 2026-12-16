import Q484.Spectral.AssignedTransport
import Q484.Spectral.JetMain

namespace Q484.Spectral
open Real Polynomial Q484.Criterion Matrix
open scoped Classical

variable {s d t A r : ℕ} {I H : Type} [Fintype I] [Fintype H]
  [DecidableEq I] [DecidableEq H]

theorem pathGauge_degenerate {Systems Node Entry ι : Type} [Fintype ι] [DecidableEq ι]
    (a base : ℝ) (ha : 0 < a) (hb : 0 ≤ base)
    (φ : Systems → ((∀ i, siteBasis s d t i) → ℂ) → ℝ) (hn : ∀ b T, 0 ≤ φ b T)
    (position : (∀ i, siteBasis s d t i) → Fin t → Entry)
    (value : Node → Entry → ℂ)
    (model : ∀ b (k : Node ⊕ Node),
      ∃ M : (Fin s → Fin 2) → ℕ → Matrix ι ι ℂ,
      ∃ R : Matrix ι (EndIndex s d) ℂ, ∃ L : Matrix (EndIndex s d) ι ℂ,
      (∀ y i, Sum.elim value (fun j u => star (value j u)) k (position y i) =
        (L * gaugeProduct (M (fun j => y (.inr j) i)) s * R)
          (y (.inl 1) i) (y (.inl 0) i)) ∧
      φ b (chainOutput M R L) ≤ exp (base * log 2 / a)) :
    ∃ p : Node ⊕ Node → Entry → ℂ[X], ∃ e : Node ⊕ Node → ℕ,
      (∀ k i, (p k i).natDegree ≤ e k) ∧
      (∀ k j, (p (.inl k) j).eval 0 = value k j) ∧
      (∀ k j, (p (.inr k) j).eval 0 = star (value k j)) ∧
      (∀ b k, ∀ z : ℂ, z ≠ 0 →
        a * (log (φ b (fun y => ∏ i, (p k (position y i)).eval z)) / log 2) ≤ base) := by
  let p := fun (k : Node ⊕ Node) (j : Entry) =>
    Polynomial.C (Sum.elim value (fun n u => star (value n u)) k j)
  refine ⟨p, fun _ => 0, ?_, ?_, ?_, ?_⟩
  · intro k i
    simp [p]
  · intro k j
    simp [p]
  · intro k j
    simp [p]
  · intro b k z _
    obtain ⟨M, R, L, h, bound⟩ := model b k
    refine jetMainOfChain a base ha hb (φ b) (hn b) M R L
      (fun y i => p k (position y i)) z ?_ bound
    intro y i
    simpa only [p, Polynomial.eval_C] using h y i

set_option maxHeartbeats 1200000 in
theorem assignedPathGauge {ρ : ℕ} (hr : 0 < r) (a base : ℝ) (ha : 0 < a) (hb : 0 ≤ base)
    (φ : ((∀ i, siteBasis s d t i) → ℂ) → ℝ) (hn : ∀ T, 0 ≤ φ T)
    (χ : ∀ n : ℕ, ((∀ i, Fin n → siteBasis s d t i) → ℂ) → ℝ)
    (ψ : ∀ n : ℕ, ((∀ i, Fin (n * (t*s*((r-1)^2)) + 1) × (Fin n → siteBasis s d t i)) → ℂ) → ℝ)
    (mult : ∀ n T, χ n (sitePower n T) = (φ T) ^ n)
    (mono : ∀ n (A : ∀ i, Matrix (Fin n → siteBasis s d t i)
      (Fin (n * (t*s*((r-1)^2)) + 1) × (Fin n → siteBasis s d t i)) ℂ) V, χ n (contractSites A V) ≤ ψ n V)
    (add : ∀ n U, ψ n (blockTensor U) = ∑ j, χ n (U j))
    (nonneg : ∀ n T, 0 ≤ χ n T)
    (scalar : ∀ n (c : ℂ) T, χ n (c • T) ≤ χ n T)
    (f : GaussianInt →+* ℂ) (l m : ℕ) (z : ℂ) (hz : z ≠ 0)
    (c : (Fin s → Fin 2) → ℕ → Fin A → Matrix H H GaussianInt[X])
    (P : (Fin s → Fin 2) → ℕ → Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
    (Q : (Fin s → Fin 2) → ℕ → Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X])
    (R : Matrix (Fin A × (I × H)) (EndIndex s d) ℂ)
    (L : Matrix (EndIndex s d) (Fin A × (I × H)) ℂ)
    (bit : ∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
      c w i.val = c w' i.val ∧ P w i.val = P w' i.val ∧ Q w i.val = Q w' i.val)
    (bound : ∀ (U : (Fin s → Fin 2) → ℕ →
        Matrix (Fin (packingBound A r s) × H) (Fin (packingBound A r s) × H) ℂ)
      (D : (Fin s → Fin 2) → ℕ → Matrix (gaugeRepeatState I H A r s) (gaugeRepeatState I H A r s) ℂ)
      (R' : Matrix (gaugeRepeatState I H A r s) (EndIndex s d) ℂ)
      (L' : Matrix (EndIndex s d) (gaugeRepeatState I H A r s) ℂ),
      (∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
        U w i.val = U w' i.val ∧ D w i.val = D w' i.val) →
      (∀ w (i : Fin s), (D w i.val).rank ≤ ρ) →
      φ (chainOutput (fun w j => Matrix.kronecker (1 : Matrix (Fin r × I) (Fin r × I) ℂ)
        (U w j) + D w j) R' L') ≤ exp (base * log 2 / a))
    (entry : (∀ i, siteBasis s d t i) → Fin t → ℂ)
    (he : ∀ y i, entry y i =
      (L * gaugeProduct (fun j =>
        (assignedPolynomial (c (fun u => y (.inr u) i) j)
          (P (fun u => y (.inr u) i) j) (Q (fun u => y (.inr u) i) j)).map
            (gaussianEval f (l+m) z)) s * R) (y (.inl 1) i) (y (.inl 0) i)) :
    ∃ M : (Fin s → Fin 2) → ℕ → Matrix (Fin A × (I × H)) (Fin A × (I × H)) ℂ,
    ∃ R' : Matrix (Fin A × (I × H)) (EndIndex s d) ℂ,
    ∃ L' : Matrix (EndIndex s d) (Fin A × (I × H)) ℂ,
    (∀ y i, entry y i = (L' * gaugeProduct (M (fun j => y (.inr j) i)) s * R')
      (y (.inl 1) i) (y (.inl 0) i)) ∧
    φ (chainOutput M R' L') ≤ exp (base * log 2 / a) := by
  exact ⟨fun w j => (assignedPolynomial (c w j) (P w j) (Q w j)).map
    (gaussianEval f (l+m) z), R, L, he,
    assignedTransport hr a base ha hb φ hn χ ψ mult mono add nonneg scalar
      f l m z hz c P Q R L bit bound⟩

end Q484.Spectral
