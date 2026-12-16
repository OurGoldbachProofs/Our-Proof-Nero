import Q484.MovingCompare.JetRaw

namespace Q484.MovingCompare
open Q484.Upper Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {s d : ℕ}

structure JetDigits (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K)
    (base : Entry s d → K) (precision : ℝ) (k : ℕ) where
  A : Type
  I : Type
  H : Type
  L : Type
  S : Type
  X : Type
  [finA : Fintype A]
  [decA : DecidableEq A]
  [finI : Fintype I]
  [decI : DecidableEq I]
  [neI : Nonempty I]
  [finH : Fintype H]
  [decH : DecidableEq H]
  [finX : Fintype X]
  [decX : DecidableEq X]
  ρ : ℕ
  D : Type
  Z : D → Matrix X X K
  digit : L → List D
  core : D → Matrix X X ℂ
  error : D → Matrix X X ℂ
  ε : D → Matrix X X ℂ
  B : ℝ
  α : ℝ
  hnorm : 1 ≤ B
  hα : 0 ≤ α
  terms : S → List (K × List L)
  corr : S → Matrix X X K
  word : (Fin s → Fin 2) → List S
  out : Matrix (ChainEnd s d) X K
  input : Matrix X (ChainEnd s d) K
  actual : fieldArray (fun l => ((digit l).map Z).prod) terms corr word out input = base
  cost : D → ℕ
  B₀ : ℝ
  δ : ℝ
  R : ℝ
  P : ℝ
  C : ℝ
  T : ℝ
  loss : ℝ
  hB : 1 ≤ B₀ + δ
  hd : 0 ≤ δ
  hp : 0 ≤ P
  hc : 0 ≤ C
  small : ∀ l, (Fintype.card X : ℝ)^(digit l).length * ((digit l).length + 1 : ℕ) *
    B^(digit l).length * α ≤ δ
  split : ∀ l, ∀ a ∈ digit l,
    (Z a).map (orbitEmbedding τ g) = core a + error a + ε a ∧
    ∀ j k, ‖core a j k‖ ≤ B ∧ ‖core a j k + ε a j k‖ ≤ B ∧ ‖ε a j k‖ ≤ α
  hb : ∀ l j k, ‖orbitEmbedding τ g (((digit l).map Z).prod j k)‖ ≤ B₀
  hT : ∀ a j k, ‖orbitEmbedding τ g (corr a j k)‖ ≤ T
  hR : P * (B₀ + δ) + T ≤ R
  ho : ∀ a b, ‖orbitEmbedding τ g (out a b)‖ ≤ R
  hi : ∀ a b, ‖orbitEmbedding τ g (input a b)‖ ≤ R
  hs : ∀ a, stationCost (Fintype.card X) (B₀ + δ)
    ((terms a).map fun c => (orbitEmbedding τ g c.1, c.2)) ≤ P
  hw : ∀ w, (Fintype.card X : ℝ) * R *
    ((Fintype.card X : ℝ) ^ (word w).length * ((word w).length + 1 : ℕ) *
      R ^ (word w).length) * P ≤ C
  hcost : (Fintype.card (Entry s d) : ℝ) * C ≤ (2 : ℝ) ^ loss
  hprec : δ * (2 : ℝ)^loss ≤ (2 : ℝ)^(-precision)
  i : Matrix ((H × A) × I) X ℂ
  p : Matrix X ((H × A) × I) ℂ
  hip : p * i = 1
  M : D → A → Matrix H H ℂ
  grid : ∀ z, (i * core z * p - repeatedBlock I (Matrix.blockDiagonal (M z))).rank ≤ cost z
  label : (Fin s → Fin 2) → ℕ → S
  hword : ∀ w, word w = (List.range s).reverse.map (label w)
  bit : ∀ (j : Fin s) (w w' : Fin s → Fin 2), w j = w' j → label w j.val = label w' j.val
  U : ℝ
  V : ℝ
  E : ℝ
  hU : ∀ x y, ‖i x y‖ ≤ U
  hV : ∀ x y, ‖p x y‖ ≤ V
  bound :
    let σ := (orbitEmbedding τ g).toRingHom
    let coeff := fun a => (terms a).map fun c => (σ c.1,c.2)
    let main := fun z => repeatedBlock I (Matrix.blockDiagonal
      (fun a => station (fun l => ((digit l).map fun z => M z a).prod) (coeff z)))
    ∀ a x y, ‖main a x y‖ ≤ E
  pos : 0 ≤ (Fintype.card X : ℝ)^2 * U * R * V + E
  rank :
    let σ := (orbitEmbedding τ g).toRingHom
    let coeff := fun a => (terms a).map fun c => (σ c.1,c.2)
    ∀ a, ((corr a).map σ).rank +
      (((coeff a).map fun t => if t.2.isEmpty then
        Fintype.card ((H × A) × I) - Fintype.card X else 0).sum +
        ((coeff a).map fun t => (t.2.map fun l =>
          ((digit l).map fun z => (error z).rank).sum +
          ((if (digit l).isEmpty then Fintype.card ((H × A) × I) - Fintype.card X else 0) +
            ((digit l).map cost).sum)).sum).sum) ≤ ρ
  hLeft : (Fintype.card X : ℝ) * (R * V) ≤ 2^k
  hRight : (Fintype.card X : ℝ) * (U * R) ≤ 2^k
  hMain : E ≤ 2^k
  hFull : E + ((Fintype.card X : ℝ)^2 * U * R * V + E) ≤ 2^k
  hFactor : (Fintype.card (RoundState (Fintype.card A) I H) : ℝ) *
    ((Fintype.card X : ℝ)^2 * U * R * V + E) ≤ 2^k

attribute [instance] JetDigits.finA JetDigits.decA JetDigits.finI JetDigits.decI JetDigits.neI
  JetDigits.finH JetDigits.decH JetDigits.finX JetDigits.decX

variable {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {base : Entry s d → K} {precision : ℝ} {k : ℕ}
    (v : JetDigits τ g base precision k)

theorem JetDigits.selection (l : v.L) :
    ∃ W : Matrix v.X v.X ℂ, (((v.digit l).map v.core).prod - W).rank ≤
      ((v.digit l).map fun z => (v.error z).rank).sum ∧
      ∀ j k, ‖W j k - orbitEmbedding τ g (((v.digit l).map v.Z).prod j k)‖ ≤ v.δ := by
  have h := v.split l
  obtain ⟨W,hr,he⟩ := orbitWordSelection (orbitEmbedding τ g).toRingHom v.Z
    v.core v.error v.ε (v.digit l) v.B v.α v.hnorm v.hα (fun a ha => (h a ha).1)
    (fun a ha j k => ((h a ha).2 j k).1)
    (fun a ha j k => ((h a ha).2 j k).2.1)
    (fun a ha j k => ((h a ha).2 j k).2.2)
  exact ⟨W,hr,fun j k => (he j k).trans (v.small l)⟩

def JetDigits.raw : JetRaw τ g base precision k where
  A := v.A
  I := v.I
  H := v.H
  L := v.L
  S := v.S
  X := v.X
  ρ := v.ρ
  letters := fun l => ((v.digit l).map v.Z).prod
  terms := v.terms
  corr := v.corr
  word := v.word
  out := v.out
  input := v.input
  actual := v.actual
  ideal := fun l => ((v.digit l).map v.core).prod
  r := fun l => ((v.digit l).map fun z => (v.error z).rank).sum
  cost := fun l => (if (v.digit l).isEmpty then
    Fintype.card ((v.H × v.A) × v.I) - Fintype.card v.X else 0) + ((v.digit l).map v.cost).sum
  B₀ := v.B₀
  δ := v.δ
  R := v.R
  P := v.P
  C := v.C
  T := v.T
  loss := v.loss
  hB := v.hB
  hd := v.hd
  hp := v.hp
  hc := v.hc
  sel := v.selection
  hb := v.hb
  hT := v.hT
  hR := v.hR
  ho := v.ho
  hi := v.hi
  hs := v.hs
  hw := v.hw
  hcost := v.hcost
  hprec := v.hprec
  i := v.i
  p := v.p
  hip := v.hip
  M := fun l a => ((v.digit l).map fun z => v.M z a).prod
  grid := fun l => orbit_word_rank v.i v.p v.hip v.core v.M v.cost v.grid (v.digit l)
  label := v.label
  hword := v.hword
  bit := v.bit
  U := v.U
  V := v.V
  E := v.E
  hU := v.hU
  hV := v.hV
  bound := v.bound
  pos := v.pos
  rank := v.rank
  hLeft := v.hLeft
  hRight := v.hRight
  hMain := v.hMain
  hFull := v.hFull
  hFactor := v.hFactor

end
end Q484.MovingCompare
