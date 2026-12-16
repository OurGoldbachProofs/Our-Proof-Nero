import Q484.Compression.BoxCoset
noncomputable section
namespace Q484.Compression
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Kronecker Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}

structure BoxInputs (Ξ X D κ W : Type) (k m J d₀ N : ℕ) (full : Finset σ)
    (q : Fin n₀ → ℕ) [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] where
  Λ : Type
  [finΛ : Fintype Λ]
  [decΛ : DecidableEq Λ]
  H : AddSubgroup (Fin n₀ → ZMod N)
  [finH : Fintype H]
  e : Λ ≃ D × H
  p₀ : (↥full → D) × (W × (Fin k → Fin N))
  j₀ : ↥full

  letter : Ξ → (Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ) ⊕ Finset (Fin k)
  x : Ξ → Finset (Fin k) → (Fin k → Fin N) → W → κ → ℤ
  v₀ : ↥full → Λ → Fin n₀ → ZMod N
  B₀ : ↥full → Fin n₀ → ℂ
  rep : ↥full → D → Fin n₀ → ZMod N
  he : ∀ j t, v₀ j t = rep j (e t).1 + (e t).2.val
  Δ : W → κ → ↥full → Fin n₀ → ℤ
  proper : W → κ → σ → ℂ
  scalar : W → κ → (↥full → D) → ℂ
  hq : ∀ i, 0 < q i
  hsize : Nat.card (Fin n₀ → ZMod N) = N ^ Fintype.card (Fin n₀)
  hm : m * Nat.card H = d₀ * N ^ Fintype.card (Fin n₀)
  base : ↥full → Fin (tileRows d₀ (∏ i, q i)) → Fin n₀ → ℤ
  L₀ : ℝ
  ε : ℝ
  hL : 1 ≤ L₀
  hε : 0 < ε
  hbnd : ∀ j, ∀ φ : AddChar H ℂ, ∀ k : Fin m,
      ‖gridLabelB full B₀ j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base j r i)
        (tileGrouping H q hq (finDualGrid (Fin n₀) N) hsize hm (φ,k)).val)‖ ≤ L₀
  hgap : ∀ j, ∀ φ : AddChar H ℂ, ∀ a b : Fin m, a ≠ b →
      ε ≤ ‖gridLabelB full B₀ j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base j r i)
        (tileGrouping H q hq (finDualGrid (Fin n₀) N) hsize hm (φ,b)).val) -
        gridLabelB full B₀ j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base j r i)
        (tileGrouping H q hq (finDualGrid (Fin n₀) N) hsize hm (φ,a)).val)‖
  C : Matrix X (((RetainedBox full m J × (↥full → Λ)) × W) × (Fin k → Fin N)) ℂ
  R : Matrix (((RetainedBox full m J × (↥full → Λ)) × W) × (Fin k → Fin N)) X ℂ
  hrc : R * C = 1
  hcr : C * R = 1
  a₁ : ℝ
  b₁ : ℝ
  hc₁ : ∀ x y, ‖C x y‖ ≤ a₁
  hr₁ : ∀ x y, ‖R x y‖ ≤ b₁

namespace BoxInputs
variable {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

def data : (Ξ → Matrix X X ℂ) × (Ξ → ((↥full → AddChar (faceBox (fun i => N * q i)) ℂ) × (↥full → D)) → Matrix (JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) (JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) ℂ) × (Ξ → ℕ) :=
    letI := u.finΛ
    letI := u.decΛ
    let B₀ := u.B₀
    let Δ := u.Δ
    let proper := u.proper
    let scalar := u.scalar
    let v₀ := u.v₀
    let rep := u.rep
    let x := u.x

    let j₀ := u.j₀
    let letter := u.letter
    let p₀ := u.p₀
    let z := gridLabelB full B₀
    let V := fun w a (t : ↥full → u.Λ) => atomPhase full (gridLabelA full v₀) z (Δ w a) (proper w a) (scalar w a (fun j => (u.e (t j)).1)) t
    let v := V
    let b := fun w a => atomLinear full z (Δ w a) (proper w a)
    let d := fun w a (p : ↥full → D) => Complex.exp (scalar w a p) *
      ∏ j, gridCharacter (fun i => (Δ w a j i : ZMod N)) (rep j (p j))
    let r := fun u l (k : W × (Fin k → Fin N)) i => ∑ a, (x u l k.2 k.1 a : ℂ) * b k.1 a i
    let c := fun u l (k : W × (Fin k → Fin N)) p => absorbPhase j₀
      (∏ a, d k.1 a p ^ x u l k.2 k.1 a) (fun _ => 1)
    let δ := fun u l (k : W × (Fin k → Fin N)) j => ∑ a, x u l k.2 k.1 a • Δ k.1 a j
    let η := (↥full → D) × (W × (Fin k → Fin N))
    let A := fun u => boxAlphabet N (fun l i => spectatorAction W (labelAction full m J) (fun w => ∑ a, (x u l i w a : ℂ) • v w a)) (letter u)
    let Z := fun b : Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ => (1 : Matrix (JetIndex (fullᶜ).card J) (JetIndex (fullᶜ).card J) ℂ) ⊗ₖ
      ((1 : Matrix (↥full → D) (↥full → D) ℂ) ⊗ₖ b)
    let Q := fun u l (p : η) => markedBlock (properTaylor full J
      (phaseCoupling (J + full.card*(m-1)) expWeight
        (∑ i ∈ fullᶜ, MvPolynomial.C (phaseCoordinates (identitySelections σ) (identityMatrix σ) (r u l p.2) i) * MvPolynomial.X i))) p
    let shifts := fun u => Sum.elim (fun _ : Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ => fun _ : η => fun _ : ↥full => (0 : Fin n₀ → ℤ))
      (fun l (p : η) => δ u l p.2) (letter u)
    let weights := fun u => Sum.elim (fun _ : Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ => fun _ : η => fun _ : ↥full => (1 : ℂ))
      (fun l (p : η) => c u l p.2 p.1) (letter u)
    let indices := fun u => Sum.elim (fun _ : Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ => ({p₀} : Finset η)) (fun _ : Finset (Fin k) => Finset.univ) (letter u)
    let passive := fun u => Sum.elim (fun b => fun _ : η => Z b) (Q u) (letter u)
    let I := Fin (tileRows d₀ (∏ i, q i))
    let F := AddChar (faceBox (fun i => N * q i)) ℂ
    let wave := fun l p j (φ : F) =>
      weights l p j * φ (-(signedFaceShift (fun i => N * q i) (shifts l p j)))
    let boundary := fun l p j =>
      (paddedExceptions (fun i => N * q i) (shifts l p j) (tileRows d₀ (∏ i, q i))).card
    let cost := fun l => ∑ p ∈ indices l, (∑ j, boundary l p j *
      ∏ _j ∈ Finset.univ.erase j, Fintype.card (I × F)) * (passive l p).rank
    let M := fun l (φ : ↥full → F) => ∑ p ∈ indices l, (∏ j, wave l p j (φ j)) • passive l p
    ((fun l => u.C * A l * u.R), cosetLetter M, cost)

def U₀ := u.data.1
theorem U₀_eq (l : Ξ) :
    letI := u.finΛ
    letI := u.decΛ
    let v := fun w a (t : ↥full → u.Λ) => atomPhase full (gridLabelA full u.v₀) (gridLabelB full u.B₀)
      (u.Δ w a) (u.proper w a) (u.scalar w a (fun j => (u.e (t j)).1)) t
    u.U₀ l = u.C * boxAlphabet N (fun s i => spectatorAction W (labelAction full m J)
      (fun w => ∑ a, (u.x l s i w a : ℂ) • v w a)) (u.letter l) * u.R := by
  rfl

def M := u.data.2.1
def cost := u.data.2.2

def bound : ℝ :=
    letI := u.finH
    let η := (↥full → D) × (W × (Fin k → Fin N))
    max ((Fintype.card ((↥full → u.H × Fin m) × (JetIndex (fullᶜ).card J × η)) : ℝ) *
        ((∏ _j : ↥full, (Fintype.card (AddChar u.H ℂ × Fin m) : ℝ) *
        (1 * (((u.L₀+1)^(m-1) * (u.ε^(m-1))⁻¹) * (m.factorial : ℝ)))) * u.b₁))
      ((Fintype.card ((↥full → u.H × Fin m) × (JetIndex (fullᶜ).card J × η)) : ℝ) *
        (u.a₁ * ∏ _j : ↥full, (Fintype.card (AddChar u.H ℂ × Fin m) : ℝ) * (u.L₀ ^ m * 1)))

theorem grid {bound : ℝ} (hb : u.bound ≤ bound) :
    let Y' := (((JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) × ((↥full → AddChar (faceBox (fun i => N * q i)) ℂ) × (↥full → D))) × (↥full → Fin (tileRows d₀ (∏ i, q i))))
    ∃ i : Matrix Y' X ℂ, ∃ p : Matrix X Y' ℂ, p * i = 1 ∧
      (∀ x y, ‖i x y‖ ≤ bound) ∧ (∀ x y, ‖p x y‖ ≤ bound) ∧
      ∀ w : List Ξ, (i * (w.map u.U₀).prod * p -
        repeatedBlock (↥full → Fin (tileRows d₀ (∏ i, q i))) (Matrix.blockDiagonal
          (fun φ => (w.map fun l => u.M l φ).prod))).rank ≤
        (if w.isEmpty then Fintype.card Y' - Fintype.card X else 0) + (w.map u.cost).sum := by
  letI := u.finΛ
  letI := u.decΛ
  letI := u.finH
  obtain ⟨i,p,h,hi,hp,hr⟩ := box_coset_stream_bound u.H full m J u.e u.p₀ u.j₀ u.letter u.x u.v₀ u.B₀ u.rep u.he u.Δ u.proper u.scalar q u.hq u.hsize u.hm u.base u.L₀ u.ε u.hL u.hε u.hbnd u.hgap u.C u.R u.hrc u.hcr u.a₁ u.b₁ u.hc₁ u.hr₁
  unfold BoxInputs.bound at hb
  obtain ⟨hl,hright⟩ := max_le_iff.mp hb
  exact ⟨i,p,h,fun a b => (hi a b).trans hl,fun a b => (hp a b).trans hright,hr⟩

end BoxInputs
end Q484.Compression




