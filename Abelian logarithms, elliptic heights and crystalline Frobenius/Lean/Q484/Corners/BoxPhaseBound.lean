import Q484.Corners.BoxPhase
import Q484.Compression.GlobalAtomSize
import Q484.Compression.BlockEntryError
import Q484.Compression.ProperEntry

namespace Q484.Corners
open Q484.Smooth Q484.Compression Q484.Readout Q484.Tensor MvPolynomial
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem boxPhaseEntrySize {σ : Type} [Fintype σ] [DecidableEq σ]
    (full : Finset σ) (m J : ℕ) (c : ℂ) (r : σ → ℂ) (L : ℝ)
    (hc : ‖c‖ = 1) (hL : 0 ≤ L) (hr : ∀ i, ‖r i‖ ≤ L)
    (i j : RetainedBox full m J) :
    let K := J + full.card * (m-1)
    ‖retainedMatrix full m J (polyMul (phaseCoupling K (fun n => c * expWeight n)
      (phaseLinear r))) i j‖ ≤ (max 1 ((Fintype.card σ : ℝ) * L)) ^ K := by
  intro K
  have eq : phaseCoupling K (fun n => c * expWeight n) (phaseLinear r) =
      C c * phaseCoupling K expWeight (phaseLinear r) := by
    simp only [phaseCoupling, map_mul, Finset.mul_sum, mul_assoc]
  rw [eq]
  unfold retainedMatrix boxMatrix
  rw [retained_mul_coeff]
  split
  next h =>
    rw [coeff_C_mul, norm_mul, hc, one_mul]
    refine (restricted_phase_coeff_bound Finset.univ K r L hL (fun t _ => hr t) _).trans ?_
    rw [Finset.card_univ]
    refine (pow_le_pow_left₀ (by positivity) (le_max_right (1 : ℝ) _) _).trans ?_
    apply pow_le_pow_right₀ (le_max_left _ _)
    have he := congrArg Finsupp.degree (tsub_add_cancel_of_le h)
    rw [map_add] at he
    exact ((Nat.le_add_right _ _).trans_eq he).trans i.val.degree_lt.le
  next => rw [norm_zero]; positivity

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W Λ₀ W₀ : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [Fintype Λ₀] [DecidableEq Λ₀] [Fintype W₀] [DecidableEq W₀]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

theorem boxPhaseBound (b : (Λ₀ × W₀) ≃ ((↥full → u.Λ) × W))
    (l : Ξ) (s : Finset (Fin k)) (hl : u.letter l = .inr s)
    (P U : ℝ) (hU : 0 ≤ U)
    (hx : ∀ i w a, ‖(u.x l s i w a : ℂ)‖ ≤ U)
    (hc : ∀ w a p, (u.scalar w a p).re = 0)
    (hz : ∀ w a j, ‖gridLabelB full u.B₀ j (u.Δ w a j)‖ ≤ P)
    (hp : ∀ w a j, j ∈ fullᶜ → ‖u.proper w a j‖ ≤ P) :
    let K := J + full.card * (m-1)
    let L := max 1 ((Fintype.card κ : ℝ) * (U * P))
    ∀ x y, ‖u.U₀ l x y‖ ≤
      (Fintype.card (RetainedBox full m J × (Λ₀ × W₀ × (Fin k → Fin N))) : ℝ)^2 *
        u.a₁ * u.b₁ * (max 1 ((Fintype.card σ : ℝ) * L))^K := by
  letI := u.finΛ
  letI := u.decΛ
  intro K L x y
  let e := reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b
  let v := fun w a (t : ↥full → u.Λ) => atomPhase full (gridLabelA full u.v₀) (gridLabelB full u.B₀)
    (u.Δ w a) (u.proper w a) (u.scalar w a (fun j => (u.e (t j)).1)) t
  let z := fun p : Λ₀ × W₀ × (Fin k → Fin N) =>
    let t := b (p.1,p.2.1)
    (∑ a, (u.x l s p.2.2 t.2 a : ℂ) • v t.2 a) t.1
  let B := fun p => retainedMatrix full m J (polyMul
    (phaseCoupling K (fun j => Complex.exp (z p).1 * expWeight j) (phaseLinear (z p).2)))
  have hb (p : Λ₀ × W₀ × (Fin k → Fin N)) (i j : RetainedBox full m J) :
      ‖B p i j - (0 : Matrix (RetainedBox full m J) (RetainedBox full m J) ℂ) i j‖ ≤
        (max 1 ((Fintype.card σ : ℝ) * L))^K := by
    let t := b (p.1,p.2.1)
    have hh := weighted_atom_size full u.v₀ u.B₀ (u.Δ t.2) (u.proper t.2)
      (fun a => u.scalar t.2 a (fun j => (u.e (t.1 j)).1)) (u.x l s p.2.2 t.2) t.1 U P hU
      (fun a => hc t.2 a (fun j => (u.e (t.1 j)).1)) (hx p.2.2 t.2) (hz t.2) (hp t.2)
    have h : ‖Complex.exp (z p).1‖ = 1 ∧ ∀ i, ‖(z p).2 i‖ ≤ (Fintype.card κ : ℝ) * (U * P) := by
      simpa only [z, v, t, Finset.sum_apply, Pi.smul_apply] using hh
    rw [Matrix.zero_apply, sub_zero]
    exact boxPhaseEntrySize full m J _ _ L h.1 (zero_le_one.trans (le_max_left _ _))
      (fun a => (h.2 a).trans (le_max_right _ _)) i j
  have he := boxPhase u b l s hl
  dsimp only at he
  rw [he]
  have he' := block_entry_error (u.C.submatrix id e) (u.R.submatrix e id) (fun _ => 0) B
    u.a₁ u.b₁ _ (fun i j => u.hc₁ i (e j)) (fun i j => u.hr₁ (e i) j) hb x y
  have hzero : Matrix.blockDiagonal (fun _ : Λ₀ × W₀ × (Fin k → Fin N) =>
      (0 : Matrix (RetainedBox full m J) (RetainedBox full m J) ℂ)) = 0 := by
    ext i j
    simp [Matrix.blockDiagonal_apply]
  rw [hzero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, sub_zero] at he'
  exact he'

end Q484.Corners

