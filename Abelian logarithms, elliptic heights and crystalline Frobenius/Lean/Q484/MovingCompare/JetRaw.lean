import Q484.MovingCompare.JetOrbit

namespace Q484.MovingCompare
open Q484.Upper Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {s d : ℕ}

structure JetRaw (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K)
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
  letters : L → Matrix X X K
  terms : S → List (K × List L)
  corr : S → Matrix X X K
  word : (Fin s → Fin 2) → List S
  out : Matrix (ChainEnd s d) X K
  input : Matrix X (ChainEnd s d) K
  actual : fieldArray letters terms corr word out input = base
  ideal : L → Matrix X X ℂ
  r : L → ℕ
  cost : L → ℕ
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
  sel : ∀ l, ∃ W : Matrix X X ℂ, (ideal l - W).rank ≤ r l ∧
    ∀ j k, ‖W j k - orbitEmbedding τ g (letters l j k)‖ ≤ δ
  hb : ∀ l j k, ‖orbitEmbedding τ g (letters l j k)‖ ≤ B₀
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
  M : L → A → Matrix H H ℂ
  grid : ∀ l, (i * ideal l * p - repeatedBlock I (Matrix.blockDiagonal (M l))).rank ≤ cost l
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
      (fun a => station (fun l => M l a) (coeff z)))
    ∀ a x y, ‖main a x y‖ ≤ E
  pos : 0 ≤ (Fintype.card X : ℝ)^2 * U * R * V + E
  rank :
    let σ := (orbitEmbedding τ g).toRingHom
    let coeff := fun a => (terms a).map fun c => (σ c.1,c.2)
    ∀ a, ((corr a).map σ).rank +
      (((coeff a).map fun t => if t.2.isEmpty then
        Fintype.card ((H × A) × I) - Fintype.card X else 0).sum +
        ((coeff a).map fun t => (t.2.map fun l => r l + cost l).sum).sum) ≤ ρ
  hLeft : (Fintype.card X : ℝ) * (R * V) ≤ 2^k
  hRight : (Fintype.card X : ℝ) * (U * R) ≤ 2^k
  hMain : E ≤ 2^k
  hFull : E + ((Fintype.card X : ℝ)^2 * U * R * V + E) ≤ 2^k
  hFactor : (Fintype.card (RoundState (Fintype.card A) I H) : ℝ) *
    ((Fintype.card X : ℝ)^2 * U * R * V + E) ≤ 2^k

attribute [instance] JetRaw.finA JetRaw.decA JetRaw.finI JetRaw.decI JetRaw.neI
  JetRaw.finH JetRaw.decH JetRaw.finX JetRaw.decX

variable {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {base : Entry s d → K} {precision : ℝ} {k : ℕ}
    (v : JetRaw τ g base precision k)

def JetRaw.leftCost := (Fintype.card v.X : ℝ) * (v.R * v.V)
def JetRaw.rightCost := (Fintype.card v.X : ℝ) * (v.U * v.R)
def JetRaw.correctionCost := (Fintype.card v.X : ℝ)^2 * v.U * v.R * v.V + v.E

theorem JetRaw.output :
    ∃ model : Entry s d → ℂ, Nonempty (ChainData τ g base model precision) ∧
      JetRound model v.label (Fintype.card v.A) v.ρ v.I v.H
        v.leftCost v.rightCost v.correctionCost v.E := by
  obtain ⟨model,chain,jet⟩ := jetOrbit τ g v.letters v.terms v.corr v.word v.out v.input
    v.ideal v.r v.cost v.B₀ v.δ v.R v.P v.C v.T v.loss precision
    v.hB v.hd v.hp v.hc v.sel v.hb v.hT v.hR v.ho v.hi v.hs v.hw v.hcost v.hprec
    v.i v.p v.hip v.M v.grid v.label v.hword v.hU v.hV v.bound v.pos v.rank
  rw [v.actual] at chain
  exact ⟨model,chain,jet⟩

end
end Q484.MovingCompare
