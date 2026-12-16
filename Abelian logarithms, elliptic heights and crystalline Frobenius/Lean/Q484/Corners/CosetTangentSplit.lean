import Q484.Compression.CosetPhysical
import Q484.Corners.CosetPhase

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
    [∀ i, NeZero (N * q i)] (u : CosetInputs Ξ X D κ W k m J d₀ N full q)

theorem cosetTangentSplit (b : (Λ₀ × W₀) ≃ ((↥full → u.Λ) × W))
    (l : Ξ) (s : Finset (Fin k)) (hl : u.letter l = .inr s)
    (H : ↥full → Fin n₀ → ℂ) (B L E U : ℝ)
    (hB : 0 ≤ B) (hL : 1 ≤ L) (hE : 0 ≤ E) (hU : 0 ≤ U)
    (hx : ∀ i w a, ‖(u.x l s i w a : ℂ)‖ ≤ U)
    (ht : ∀ w a j, ‖gridLabelB full u.B₀ j (u.Δ w a j) -
      gridLabelB full H j (u.Δ w a j)‖ ≤ E) :
    letI := u.finΛ
    letI := u.decΛ
    let e := reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b
    let v := fun Z w a (t : ↥full → u.Λ) => atomPhase full (gridLabelA full u.v₀) (gridLabelB full Z)
      (u.Δ w a) (u.proper w a) (u.scalar w a (fun j => (u.e (t j)).1)) t
    let z := fun Z (p : Λ₀ × W₀ × (Fin k → Fin N)) =>
      let y := b (p.1,p.2.1)
      (∑ a, (u.x l s p.2.2 y.2 a : ℂ) • v Z y.2 a) y.1
    let K := J + full.card * (m-1)
    let err := (Fintype.card κ : ℝ) * (U * E)
    (∀ p, ‖Complex.exp (z H p).1‖ ≤ B) →
    (∀ p i, ‖(z H p).2 i‖ ≤ L) →
    let Y := RetainedBox full m J × Λ₀ × W₀ × (Fin k → Fin N)
    let T := Matrix.blockDiagonal (fun p => retainedMatrix full m J (polyMul
      (phaseCoupling K (fun j => Complex.exp (z H p).1 * expWeight j)
        (phaseLinear (z H p).2))))
    ∀ (V : Matrix X Y ℂ) (A : Matrix Y X ℂ) (P Q M : Matrix Y Y ℂ) (R : ℕ),
    u.C.submatrix id e = V * P → u.R.submatrix e id = Q * A →
    R ^ 18 * (M - P * T * Q).rank ≤ Fintype.card Y →
    ∃ L₀ E₀ : Matrix X X ℂ, V * M * A = u.U₀ l + L₀ + E₀ ∧
      R ^ 18 * L₀.rank ≤ Fintype.card X ∧
      ∀ x y, ‖E₀ x y‖ ≤ (Fintype.card Y : ℝ)^2 *
        u.a₁ * u.b₁ * (B * K * (max 1 ((Fintype.card σ : ℝ) * (L+err)))^K * err) := by
  letI := u.finΛ
  letI := u.decΛ
  intro e v z K err hc hz Y T V A P Q M R hP hQ hr
  let model := u.C.submatrix id e * T * u.R.submatrix e id
  refine ⟨V * M * A - model, model - u.U₀ l, ?_, ?_, ?_⟩
  · abel
  · have hm : model = V * (P * T * Q) * A := by
      unfold model
      rw [hP, hQ]
      simp only [Matrix.mul_assoc]
    rw [hm, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have hs := Matrix.rank_mul_le_left u.R u.C
    rw [u.hrc, Matrix.rank_one] at hs
    have hsize := (Fintype.card_congr e).le.trans (hs.trans u.R.rank_le_card_width)
    exact (Nat.mul_le_mul_left _ ((Matrix.rank_mul_le_left _ _).trans
      (Matrix.rank_mul_le_right _ _))).trans (hr.trans hsize)
  · intro x y
    rw [Matrix.sub_apply, norm_sub_rev]
    exact u.tangent_error b l s hl H B L E U hB hL hE hU hx ht hc hz x y

end Q484.Corners
