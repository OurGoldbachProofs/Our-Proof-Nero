import Q484.Corners.CosetPhase
import Q484.Compression.GlobalAtomError
import Q484.Compression.PhysicalPhaseError

namespace Q484.Compression
open Q484.Smooth Q484.Readout Q484.Tensor Q484.Corners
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

theorem CosetInputs.tangent_error (b : (Λ₀ × W₀) ≃ ((↥full → u.Λ) × W))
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
    ∀ x y, ‖u.U₀ l x y - (u.C.submatrix id e *
      Matrix.blockDiagonal (fun p => retainedMatrix full m J (polyMul
        (phaseCoupling K (fun j => Complex.exp (z H p).1 * expWeight j)
          (phaseLinear (z H p).2)))) * u.R.submatrix e id) x y‖ ≤
      (Fintype.card (RetainedBox full m J × (Λ₀ × W₀ × (Fin k → Fin N))) : ℝ)^2 *
        u.a₁ * u.b₁ * (B * K * (max 1 ((Fintype.card σ : ℝ) * (L+err)))^K * err) := by
  letI := u.finΛ
  letI := u.decΛ
  intro e v z K err hc hz x y
  have hδ : 0 ≤ err := by unfold err; positivity
  have hp (p : Λ₀ × W₀ × (Fin k → Fin N)) :
      (z u.B₀ p).1 = (z H p).1 ∧ ∀ i, ‖(z u.B₀ p).2 i - (z H p).2 i‖ ≤ err := by
    let t := b (p.1,p.2.1)
    have hh := weighted_atom_error full (gridLabelA full u.v₀) (gridLabelB full H)
      (gridLabelB full u.B₀) (u.Δ t.2) (u.proper t.2) (fun a => u.scalar t.2 a (fun j => (u.e (t.1 j)).1))
      (u.x l s p.2.2 t.2) t.1 U E hU hE (hx p.2.2 t.2) (ht t.2)
    simpa only [z, v, t, Finset.sum_apply, Pi.smul_apply] using hh
  have hh := cosetPhase u b l s hl
  dsimp only at hh
  rw [hh]
  refine physical_phase_error full m J (u.C.submatrix id e) (u.R.submatrix e id)
    (z H) (z u.B₀) u.a₁ u.b₁ B (L + err) err
    (fun i j => u.hc₁ i (e j)) (fun i j => u.hr₁ (e i) j) hB
    (hL.trans (le_add_of_nonneg_right hδ)) hδ hc (fun p => (hp p).1)
    (fun p i => (hz p i).trans (le_add_of_nonneg_right hδ)) ?_ (fun p => (hp p).2) x y
  intro p i
  have hh' := norm_sub_norm_le ((z u.B₀ p).2 i) ((z H p).2 i)
  linarith only [hh', (hp p).2 i, hz p i]

end Q484.Compression

