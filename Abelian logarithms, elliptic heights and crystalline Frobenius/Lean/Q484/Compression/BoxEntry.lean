import Q484.Compression.ProperEntry
import Q484.Compression.BoxProperPhase
import Q484.Compression.PassiveEntry
import Q484.Compression.ModeEntry
import Q484.Compression.AtomWeight

namespace Q484.Compression

theorem box_atom_weight_norm {J A D τ : Type*} [Fintype J] [DecidableEq J]
    [Fintype A] [Fintype τ] {N : ℕ} [NeZero N]
    (j₀ : J) (scalar : A → (J → D) → ℂ) (x : A → ℤ)
    (δ : A → J → τ → ℤ) (rep : J → D → τ → ZMod N) (p : J → D)
    (hs : ∀ a p, (scalar a p).re = 0) (j : J) :
    let d := fun a => Complex.exp (scalar a p) *
      ∏ i, gridCharacter (fun k => (δ a i k : ZMod N)) (rep i (p i))
    ‖absorbPhase j₀ (∏ a, d a ^ x a) (fun _ => 1) j‖ ≤ 1 :=
  atom_weight_norm j₀ (fun a => scalar a p) x δ rep p (fun a => hs a p) j

end Q484.Compression

noncomputable section
namespace Q484.Compression.BoxInputs
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Kronecker Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3100000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

theorem M_bound (B : ℕ) (P : ℝ) (hP : 0 ≤ P)
    (hoff : ∀ ξ l i w a, (u.x ξ l i w a).natAbs ≤ B)
    (hp : ∀ w a i, i ∈ fullᶜ → ‖u.proper w a i‖ ≤ P)
    (hs : ∀ w a p, (u.scalar w a p).re = 0) :
    ∀ j l, u.letter j = .inr l → ∀ a i y, ‖u.M j a i y‖ ≤
      (Fintype.card ((↥full → D) × (W × (Fin k → Fin N))) : ℝ) *
      (max 1 ((fullᶜ).card * ((Fintype.card κ : ℝ) * ((B : ℝ) * P)))) ^ J := by
  let η := (↥full → D) × (W × (Fin k → Fin N))
  let R := (Fintype.card κ : ℝ) * ((B : ℝ) * P)
  let U := (max 1 ((fullᶜ).card * R)) ^ J
  have hR : 0 ≤ R := by unfold R; positivity
  have hU : 1 ≤ U := one_le_pow₀ (le_max_left _ _)
  let x := u.x
  let d := fun w a (p : ↥full → D) => Complex.exp (u.scalar w a p) *
    ∏ j, gridCharacter (fun i => (u.Δ w a j i : ZMod N)) (u.rep j (p j))
  let c := fun ξ l (p : η) => absorbPhase u.j₀
    (∏ a, d p.2.1 a p.1 ^ x ξ l p.2.2 p.2.1 a) (fun _ => 1)
  let δ := fun ξ l (p : η) j => ∑ a, x ξ l p.2.2 p.2.1 a • u.Δ p.2.1 a j
  let Z := fun b : Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ => (1 : Matrix (JetIndex (fullᶜ).card J) (JetIndex (fullᶜ).card J) ℂ) ⊗ₖ
    ((1 : Matrix (↥full → D) (↥full → D) ℂ) ⊗ₖ b)
  let Q := fun ξ l (p : η) => markedBlock (properTaylor full J
    (phaseCoupling (J + full.card*(m-1)) expWeight
      (∑ i ∈ fullᶜ, MvPolynomial.C (phaseCoordinates (identitySelections σ) (identityMatrix σ)
        (u.properPhase ξ l p.2) i) * MvPolynomial.X i))) p
  let shifts := fun ξ => Sum.elim (fun _ : Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ => fun _ : η => fun _ : ↥full => (0 : Fin n₀ → ℤ))
    (δ ξ) (u.letter ξ)
  let weights := fun ξ => Sum.elim (fun _ : Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ => fun _ : η => fun _ : ↥full => (1 : ℂ))
    (c ξ) (u.letter ξ)
  let indices := fun ξ => Sum.elim (fun _ : Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ => ({u.p₀} : Finset η))
    (fun _ : Finset (Fin k) => Finset.univ) (u.letter ξ)
  let passive := fun ξ => Sum.elim (fun b => fun _ : η => Z b) (Q ξ) (u.letter ξ)
  have hw (ξ) (p : η) (_ : p ∈ indices ξ) (j) : ‖weights ξ p j‖ ≤ 1 := by
    unfold weights
    cases u.letter ξ with
    | inl t => exact norm_one.le
    | inr l =>
      exact box_atom_weight_norm (N := N) u.j₀ (u.scalar p.2.1) (x ξ l p.2.2 p.2.1)
        (u.Δ p.2.1) u.rep p.1 (hs p.2.1) j
  intro j l hj a i y
  have hpass (_ : Unit) (p : η) (_ : p ∈ indices j) (v w) : ‖passive j p v w‖ ≤ U := by
    unfold passive
    rw [hj]
    exact passive_marked_entry _ p hU (properTaylor_phase_bound full J
      (J + full.card*(m-1)) (u.properPhase j l p.2) R hR
      (u.properPhase_bound B P hoff hp j l p.2)) v w
  exact mode_coset_entry (fun i => N*q i) (fun _ : Unit => indices j)
    (fun _ => weights j) (fun _ => shifts j) (fun _ => passive j) U
    (zero_le_one.trans hU) (fun _ => hw j) hpass () a i y

end Q484.Compression.BoxInputs
