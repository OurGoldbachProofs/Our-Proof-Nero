import Q484.Local.WaveShear

namespace Q484.Mixed
open Q484.Local MvPolynomial

variable {X F L V I Drow : Type} [Field F] [NontriviallyNormedField L]

open scoped Classical in
noncomputable def maskMatrix {R : Type*} [Zero R] (mask : X → X → Prop)
    (M : Matrix X X R) : Matrix X X R :=
  Matrix.of fun i j => if mask i j then M i j else 0

theorem masked_matrix (raw : Matrix X X (MvPolynomial V F)) (original : Matrix X X L)
    (π : Equiv.Perm X) (σ : F →+* L) (x : V → L) (mask : X → X → Prop)
    {degree : ℕ} {err B : ℝ} (he : 0 ≤ err) (hB : 0 ≤ B)
    (h : ∀ i j, (raw i j).totalDegree ≤ degree ∧
      ‖(original - ((waveShear π raw).map (MvPolynomial.map σ)).map (eval x)) i j‖ ≤ err ∧
      ‖original i j‖ ≤ B) :
    let P := maskMatrix mask raw
    let M := maskMatrix (fun i j => mask (π i) (π j)) original
    ∀ i j, (P i j).totalDegree ≤ degree ∧
      ‖(M - ((waveShear π P).map (MvPolynomial.map σ)).map (eval x)) i j‖ ≤ err ∧
      ‖M i j‖ ≤ B := by
  classical
  intro P M i j
  refine ⟨?_, ?_⟩
  · by_cases hij : mask i j
    · simpa [P, maskMatrix, hij] using (h i j).1
    · simp [P, maskMatrix, hij]
  · by_cases hij : mask (π i) (π j)
    · simpa [M, P, maskMatrix, waveShear, hij] using (h i j).2
    · simp [M, P, maskMatrix, waveShear, hij, he, hB]

theorem block_masked_matrix
    (raw : Matrix (I × Drow) (I × Drow) (MvPolynomial V F))
    (original : Matrix (I × Drow) (I × Drow) L)
    (π : Equiv.Perm (I × Drow)) (σ : F →+* L) (x : V → L)
    {degree : ℕ} {err B : ℝ} (he : 0 ≤ err) (hB : 0 ≤ B)
    (h : ∀ i j, (raw i j).totalDegree ≤ degree ∧
      ‖(original - ((waveShear π raw).map (MvPolynomial.map σ)).map (eval x)) i j‖ ≤ err ∧
      ‖original i j‖ ≤ B) :
    let P := maskMatrix (fun i j => i.1 = j.1) raw
    let M := maskMatrix (fun i j => (π i).1 = (π j).1) original
    (∀ i j, i.1 ≠ j.1 → P i j = 0) ∧
    (∀ i j, (π i).1 ≠ (π j).1 → M i j = 0) ∧
    ∀ i j, (P i j).totalDegree ≤ degree ∧
      ‖(M - ((waveShear π P).map (MvPolynomial.map σ)).map (eval x)) i j‖ ≤ err ∧
      ‖M i j‖ ≤ B := by
  classical
  intro P M
  refine ⟨?_, ?_, masked_matrix raw original π σ x (fun i j => i.1 = j.1) he hB h⟩
  · intro i j hij
    simp [P, maskMatrix, hij]
  · intro i j hij
    simp [M, maskMatrix, hij]

end Q484.Mixed
