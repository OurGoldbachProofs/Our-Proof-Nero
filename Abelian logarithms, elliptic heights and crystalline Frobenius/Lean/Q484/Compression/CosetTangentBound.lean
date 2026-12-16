import Q484.Compression.CosetPhysical
import Q484.Compression.GlobalAtomSize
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

theorem CosetInputs.tangent_bound (b : (Λ₀ × W₀) ≃ ((↥full → u.Λ) × W))
    (l : Ξ) (s : Finset (Fin k)) (hl : u.letter l = .inr s)
    (H : ↥full → Fin n₀ → ℂ) (P E U : ℝ)
    (hE : 0 ≤ E) (hU : 0 ≤ U)
    (hx : ∀ i w a, ‖(u.x l s i w a : ℂ)‖ ≤ U)
    (ht : ∀ w a j, ‖gridLabelB full u.B₀ j (u.Δ w a j) -
      gridLabelB full H j (u.Δ w a j)‖ ≤ E)
    (hc : ∀ w a p, (u.scalar w a p).re = 0)
    (hz : ∀ w a j, ‖gridLabelB full H j (u.Δ w a j)‖ ≤ P)
    (hp : ∀ w a j, j ∈ fullᶜ → ‖u.proper w a j‖ ≤ P) :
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
    let L := max 1 ((Fintype.card κ : ℝ) * (U * P))
    ∀ x y, ‖u.U₀ l x y - (u.C.submatrix id e *
      Matrix.blockDiagonal (fun p => retainedMatrix full m J (polyMul
        (phaseCoupling K (fun j => Complex.exp (z H p).1 * expWeight j)
          (phaseLinear (z H p).2)))) * u.R.submatrix e id) x y‖ ≤
      (Fintype.card (RetainedBox full m J × (Λ₀ × W₀ × (Fin k → Fin N))) : ℝ)^2 *
        u.a₁ * u.b₁ * ((1 : ℝ) * K * (max 1 ((Fintype.card σ : ℝ) * (L+err)))^K * err) := by
  letI := u.finΛ
  letI := u.decΛ
  intro e v z K err L
  have h (p : Λ₀ × W₀ × (Fin k → Fin N)) :
      ‖Complex.exp (z H p).1‖ = 1 ∧ ∀ i, ‖(z H p).2 i‖ ≤ (Fintype.card κ : ℝ) * (U * P) := by
    let t := b (p.1,p.2.1)
    have hh := weighted_atom_size full u.v₀ H (u.Δ t.2) (u.proper t.2) (fun a => u.scalar t.2 a (fun j => (u.e (t.1 j)).1))
      (u.x l s p.2.2 t.2) t.1 U P hU (fun a => hc t.2 a (fun j => (u.e (t.1 j)).1)) (hx p.2.2 t.2) (hz t.2) (hp t.2)
    simpa only [z, v, t, Finset.sum_apply, Pi.smul_apply] using hh
  exact u.tangent_error b l s hl H 1 L E U zero_le_one (le_max_left _ _) hE hU hx ht
    (fun p => (h p).1.le) (fun p i => ((h p).2 i).trans (le_max_right _ _))

end Q484.Compression

