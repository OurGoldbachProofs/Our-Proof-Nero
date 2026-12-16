import Q484.Upper.Chain

namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Spectral Q484.Quant

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-- Data for one conjugate, including its own state spaces and the two
realizations before and after the changes to the letters. -/
structure ChainData {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {s d : ℕ}
    (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K) (base : Entry s d → K)
    (model : Entry s d → ℂ) (P : ℝ) where
  X : Type
  H : Type
  A : Type
  I : Type
  L : Type
  S : Type
  [finX : Fintype X]
  [decX : DecidableEq X]
  [finH : Fintype H]
  [decH : DecidableEq H]
  [finA : Fintype A]
  [decA : DecidableEq A]
  [finI : Fintype I]
  [decI : DecidableEq I]
  U : L → Matrix X X ℂ
  V : L → Matrix X X ℂ
  terms : S → List (ℂ × List L)
  corr : S → Matrix X X ℂ
  word : (Fin s → Fin 2) → List S
  out : Matrix (ChainEnd s d) X ℂ
  input : Matrix X (ChainEnd s d) ℂ
  actual : ∀ j, orbitEmbedding τ g (base j) =
    orbitSlice (fun a => station U (terms a) + corr a) word out input j
  realization : model = orbitSlice (fun a => station V (terms a) + corr a) word out input
  i : Matrix ((H × A) × I) X ℂ
  p : Matrix X ((H × A) × I) ℂ
  hip : p * i = 1
  M : L → A → Matrix H H ℂ
  B : ℝ
  R : ℝ
  stationBudget : ℝ
  C : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  loss : ℝ
  hB : 1 ≤ B
  hd : 0 ≤ x+y+z
  hp : 0 ≤ stationBudget
  hc : 0 ≤ C
  h : ∀ l a b, entryApprox B (x+y+z) (U l a b) (V l a b)
  hu : ∀ a j k, ‖(station U (terms a) + corr a) j k‖ ≤ R
  hv : ∀ a j k, ‖(station V (terms a) + corr a) j k‖ ≤ R
  ho : ∀ a b, ‖out a b‖ ≤ R
  hi : ∀ a b, ‖input a b‖ ≤ R
  hs : ∀ a, stationCost (Fintype.card X) B (terms a) ≤ stationBudget
  hw : ∀ w, (Fintype.card X : ℝ) * R *
    ((Fintype.card X : ℝ) ^ (word w).length * ((word w).length + 1 : ℕ) *
      R ^ (word w).length) * stationBudget ≤ C
  hcost : (Fintype.card (Entry s d) : ℝ) * C ≤ (2 : ℝ) ^ loss
  hprec : (x+y+z) * (2 : ℝ)^loss ≤ (2 : ℝ)^(-P)

theorem ChainData.bound {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {s d : ℕ}
    {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {base : Entry s d → K}
    {model : Entry s d → ℂ} {P : ℝ} (D : ChainData τ g base model P) :
    arrayNorm ((fun j => orbitEmbedding τ g (base j)) - model) ≤ (2 : ℝ) ^ (-P) := by
  letI := D.finX
  letI := D.decX
  letI := D.finH
  letI := D.decH
  letI := D.finA
  letI := D.decA
  letI := D.finI
  letI := D.decI
  rw [D.realization]
  exact (orbit_chain τ g base D.U D.V D.terms D.corr D.word D.out D.input
    D.actual D.i D.p D.hip D.M D.B D.R D.stationBudget D.C D.x D.y D.z D.loss P
    D.hB D.hd D.hp D.hc D.h D.hu D.hv D.ho D.hi D.hs D.hw D.hcost D.hprec).1

end Q484.Upper
