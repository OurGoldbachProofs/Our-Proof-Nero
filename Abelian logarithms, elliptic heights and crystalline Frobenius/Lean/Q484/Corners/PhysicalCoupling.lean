import Q484.Corners.GlobalPhase
namespace Q484.Corners
open Q484.Smooth Q484.Compression Q484.Readout Q484.Tensor
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W Λ₀ W₀ : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [Fintype Λ₀] [DecidableEq Λ₀] [Fintype W₀] [DecidableEq W₀]
    [∀ i, NeZero (N * q i)] (u : GlobalInputs Ξ X D κ W k m J d₀ N full q)

theorem physicalCoupling_rank (b : (Λ₀ × W₀) ≃ ((↥full → u.Λ) × W))
    (l : Ξ) (s : Finset (Fin k)) (hl : u.letter l = .inr s) :
    letI := u.finΛ
    letI := u.decΛ
    let e := reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b
    let v := fun w a => atomPhase full (gridLabelA full u.v₀) (gridLabelB full u.B₀)
      (u.Δ w a) (u.proper w a) (u.scalar w a)
    let z := fun p : Λ₀ × W₀ × (Fin k → Fin N) =>
      let y := b (p.1,p.2.1)
      (∑ a, (u.x l s p.2.2 y.2 a : ℂ) • v y.2 a) y.1
    let Y := RetainedBox full m J × Λ₀ × W₀ × (Fin k → Fin N)
    let B := Matrix.blockDiagonal (fun p => retainedMatrix full m J (polyMul
        (phaseCoupling (J + full.card * (m-1)) (fun j => Complex.exp (z p).1 * expWeight j)
          (phaseLinear (z p).2))))
    ∀ (V : Matrix X Y ℂ) (A : Matrix Y X ℂ) (L D M : Matrix Y Y ℂ) (R : ℕ),
    u.C.submatrix id e = V * L → u.R.submatrix e id = D * A →
    R ^ 18 * (M - L * B * D).rank ≤ Fintype.card Y →
    R ^ 18 * (V * M * A - u.U₀ l).rank ≤ Fintype.card X := by
  letI := u.finΛ
  letI := u.decΛ
  intro e v z Y B V A L D M R hL hD herr
  have hu : u.U₀ l = u.C.submatrix id e * B * u.R.submatrix e id :=
    globalPhase u b l s hl
  rw [hu, hL, hD]
  have he : V * L * B * (D * A) = V * (L * B * D) * A := by
    simp only [Matrix.mul_assoc]
  rw [he, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hc := Matrix.rank_mul_le_left u.R u.C
  rw [u.hrc, Matrix.rank_one] at hc
  have hsize := (Fintype.card_congr e).le.trans (hc.trans u.R.rank_le_card_width)
  exact (Nat.mul_le_mul_left _ ((Matrix.rank_mul_le_left _ _).trans
    (Matrix.rank_mul_le_right _ _))).trans (herr.trans hsize)

end Q484.Corners

