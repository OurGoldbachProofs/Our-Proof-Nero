import Q484.MovingCompare.JetShiftOrbit
import Q484.Compression.ProductBounds

namespace Q484.MovingCompare
open Q484.Upper Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s : ℕ}
    {X : Type} [Fintype X] [DecidableEq X]


private theorem shiftWordBound {Ξ : Type} (V : Ξ → Matrix X X ℂ)
    (w : List Ξ) {b : ℝ} (h : ∀ a ∈ w, ∀ i j, ‖V a i j‖ ≤ b) (i j : X) :
    ‖(w.map V).prod i j‖ ≤ ((Fintype.card X : ℝ) * b)^w.length := by
  induction w generalizing i j with
  | nil =>
    by_cases he : i = j <;> simp [he]
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    exact (productEntry_norm_le (h a (by simp))
      (ih (fun z hz => h z (List.mem_cons_of_mem _ hz))) i j).trans (by apply le_of_eq; ring)

variable {Ξ : Type}

structure ShiftWord (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K)
    (x : ℝ) (Z : Ξ → Matrix X X K) (digits : Fin (m*s) × Bool → ℤ → List Ξ)
    (bits r : ℕ) (B₀ T R₀ precision : ℝ) (k d : ℕ) where
  A : Type
  I : Type
  H : Type
  [finA : Fintype A]
  [decA : DecidableEq A]
  [finI : Fintype I]
  [decI : DecidableEq I]
  [neI : Nonempty I]
  [finH : Fintype H]
  [decH : DecidableEq H]
  core : Ξ → Matrix X X ℂ
  error : Ξ → Matrix X X ℂ
  ε : Ξ → Matrix X X ℂ
  i : Matrix ((H × A) × I) X ℂ
  p : Matrix X ((H × A) × I) ℂ
  hip : p * i = 1
  M : Ξ → A → Matrix H H ℂ
  cost : Ξ → ℕ
  digitSize : ℝ
  digitError : ℝ
  matrixSize : ℝ
  hDigit : 1 ≤ digitSize
  hError : 0 ≤ digitError
  split : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∀ a ∈ digits t z,
    (Z a).map (orbitEmbedding τ g) = core a + error a + ε a ∧
    ∀ j l, ‖core a j l‖ ≤ digitSize ∧ ‖core a j l + ε a j l‖ ≤ digitSize ∧
      ‖ε a j l‖ ≤ digitError
  grid : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∀ a ∈ digits t z,
    (i * core a * p - repeatedBlock I (Matrix.blockDiagonal (M a))).rank ≤ cost a
  hM : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∀ a ∈ digits t z,
    ∀ b j l, ‖M a b j l‖ ≤ matrixSize
  q : ℕ
  w : ℕ
  B : ℝ
  α : ℝ
  δ : ℝ
  R : ℝ
  P : ℝ
  C : ℝ
  loss : ℝ
  U : ℝ
  V : ℝ
  E : ℝ
  hEndpoint : R₀ ≤ R
  blockSize : ℝ
  blockCost : ℝ
  hSize : 1 ≤ blockSize
  hBlock : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
    ((Fintype.card H : ℝ) * matrixSize)^(digits t z).length ≤ blockSize
  hBlockCost : ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
    ((Fintype.card H : ℝ) * 2 * blockSize)) ≤ blockCost
  hNonneg : 0 ≤ blockCost
  hE : blockCost * blockSize ≤ E
  hmodel : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
    ((digits t z).map fun a => (error a).rank).sum ≤ q
  he : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
    (Fintype.card X : ℝ)^(digits t z).length * ((digits t z).length + 1 : ℕ) *
      digitSize^(digits t z).length * digitError ≤ α
  hcore : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
    ((Fintype.card X : ℝ) * digitSize)^(digits t z).length + α ≤ B
  hgrid : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
    (if (digits t z).isEmpty then Fintype.card ((H × A) × I) - Fintype.card X else 0) +
      ((digits t z).map cost).sum ≤ w
  hnorm : 1 ≤ B
  hα : 0 ≤ α
  hB : 1 ≤ B₀ + δ
  hd : 0 ≤ δ
  hp : 0 ≤ P
  hc : 0 ≤ C
  small : (Fintype.card X : ℝ) * 2 * B * α ≤ δ
  hP : ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      ((Fintype.card X : ℝ) * 2 * (B₀ + δ))) ≤ P
  hR : P * (B₀ + δ) + T ≤ R
  hw : (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      (m*s+1 : ℕ) * R^(m*s)) * P ≤ C
  hcost : (Fintype.card (Entry (m*s) d) : ℝ) * C ≤ (2 : ℝ)^loss
  hprec : δ * (2 : ℝ)^loss ≤ (2 : ℝ)^(-precision)
  hU : ∀ x y, ‖i x y‖ ≤ U
  hV : ∀ x y, ‖p x y‖ ≤ V
  pos : 0 ≤ (Fintype.card X : ℝ)^2 * U * R * V + E
  hLeft : (Fintype.card X : ℝ) * (R * V) ≤ 2^k
  hRight : (Fintype.card X : ℝ) * (U * R) ≤ 2^k
  hMain : E ≤ 2^k
  hFull : E + ((Fintype.card X : ℝ)^2 * U * R * V + E) ≤ 2^k
  hFactor : (Fintype.card (RoundState (Fintype.card A) I H) : ℝ) *
      ((Fintype.card X : ℝ)^2 * U * R * V + E) ≤ 2^k

attribute [instance] ShiftWord.finA ShiftWord.decA ShiftWord.finI ShiftWord.decI
  ShiftWord.neI ShiftWord.finH ShiftWord.decH


variable {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {x : ℝ}
    {Z : Ξ → Matrix X X K} {digits : Fin (m*s) × Bool → ℤ → List Ξ}
    {bits r k d : ℕ} {B₀ T R₀ precision : ℝ}
    (v : ShiftWord τ g x Z digits bits r B₀ T R₀ precision k d)

def ShiftWord.ρ := r + (waveIndices x).card * (v.q + v.w)

theorem ShiftWord.select (t : Fin (m*s) × Bool) (z : ℤ) :
    ∃ model : Matrix X X ℂ, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      (model - ((digits t z).map v.core).prod).rank ≤ v.q ∧
      ∀ j l, ‖model j l - orbitEmbedding τ g (((digits t z).map Z).prod j l)‖ ≤ v.α := by
  by_cases hz : |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊
  · have h := v.split t z hz
    obtain ⟨model,hr,he⟩ := orbitWordSelection (orbitEmbedding τ g).toRingHom Z
      v.core v.error v.ε (digits t z) v.digitSize v.digitError v.hDigit v.hError
      (fun a ha => (h a ha).1) (fun a ha j l => ((h a ha).2 j l).1)
      (fun a ha j l => ((h a ha).2 j l).2.1) (fun a ha j l => ((h a ha).2 j l).2.2)
    have hn (Y : Matrix X X ℂ) : (-Y).rank ≤ Y.rank := by
      simpa only [neg_mul, Matrix.one_mul] using Matrix.rank_mul_le_right (-1 : Matrix X X ℂ) Y
    exact ⟨model,fun _ => ⟨by simpa using (hn _).trans (hr.trans (v.hmodel t z hz)),
      fun j l => (he j l).trans (v.he t z hz)⟩⟩
  · exact ⟨0, fun h => (hz h).elim⟩

def ShiftWord.orbit (v : ShiftWord τ g x Z digits bits r B₀ T R₀ precision k d) :
    ShiftOrbit τ g x (fun t z => ((digits t z).map Z).prod) bits r B₀ T R₀ precision k d where
  A := v.A
  I := v.I
  H := v.H
  core := fun t z => ((digits t z).map v.core).prod
  model := fun t z => (v.select t z).choose
  i := v.i
  p := v.p
  hip := v.hip
  M := fun t z b => ((digits t z).map fun a => v.M a b).prod
  hBlock := fun t z hz b j l =>
    (shiftWordBound (fun a => v.M a b) (digits t z) (fun a ha => v.hM t z hz a ha b) j l).trans
      (v.hBlock t z hz)
  hmodel := fun t z hz => ((v.select t z).choose_spec hz).1
  he := fun t z hz => ((v.select t z).choose_spec hz).2
  hcore := fun t z hz j l =>
    (add_le_add (shiftWordBound v.core (digits t z)
      (fun a ha j l => ((v.split t z hz a ha).2 j l).1) j l) le_rfl).trans (v.hcore t z hz)
  hgrid := by
    intro t z hz
    refine le_trans ?_ (v.hgrid t z hz)
    simpa using orbit_word_rank v.i v.p v.hip
      (fun a : {a // a ∈ digits t z} => v.core a.val)
      (fun a => v.M a.val) (fun a => v.cost a.val)
      (fun a => v.grid t z hz a.val a.property) (digits t z).attach
  q := v.q
  w := v.w
  B := v.B
  α := v.α
  δ := v.δ
  R := v.R
  P := v.P
  C := v.C
  loss := v.loss
  U := v.U
  V := v.V
  E := v.E
  hEndpoint := v.hEndpoint
  blockSize := v.blockSize
  blockCost := v.blockCost
  hSize := v.hSize
  hBlockCost := v.hBlockCost
  hNonneg := v.hNonneg
  hE := v.hE
  hnorm := v.hnorm
  hα := v.hα
  hB := v.hB
  hd := v.hd
  hp := v.hp
  hc := v.hc
  small := v.small
  hP := v.hP
  hR := v.hR
  hw := v.hw
  hcost := v.hcost
  hprec := v.hprec
  hU := v.hU
  hV := v.hV
  pos := v.pos
  hLeft := v.hLeft
  hRight := v.hRight
  hMain := v.hMain
  hFull := v.hFull
  hFactor := v.hFactor

theorem ShiftWord.orbit_ρ : v.orbit.ρ = v.ρ := rfl

end
end Q484.MovingCompare

