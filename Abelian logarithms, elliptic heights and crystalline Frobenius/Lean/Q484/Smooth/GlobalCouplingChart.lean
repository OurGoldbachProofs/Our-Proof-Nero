import Q484.Smooth.GlobalPhysical
import Q484.Upper.CouplingChart
import Q484.Smooth.PassiveTransport
import Q484.Smooth.GlobalBlocks

namespace Q484.Smooth
open Q484.Compression Q484.Corners Q484.Upper
open scoped Kronecker

set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 6200000

variable {α β σ K G X Λ W : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Fintype σ] [DecidableEq σ]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Fintype Λ] [DecidableEq Λ]
    [Fintype W] [DecidableEq W] {d N k n : ℕ} [NeZero N] [NeZero n]

/-- A single global jet block, in the physical row order specified by e. -/
noncomputable def globalCouplingChart (τ : K →+* ℂ) (full : Finset σ) (m L J : ℕ)
    (hd : 0 < d) (hj : 0 < J)
    (v : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (ζ : K) (q : α × β → G → Fin d → ZMod N)
    (l : ↥(allSelections α (β × Fin d)) → ZMod N)
    (e : X ≃ (RetainedBox full m L × (α × β → G)) × (α × β → JetIndex d J))
    (C : Matrix X (CouplingColumns full m L Λ W k n) ℂ)
    (D : Matrix (CouplingColumns full m L Λ W k n) X ℂ)
    (S : Finset (Finset (Fin k))) (Q : ↥S → W → (↥full → Λ) → ℂ × (σ → ℂ))
    (s : Finset (Fin k)) (r : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (p : CouplingLabels full Λ W k n → α × β → G)
    (z : CouplingLabels full Λ W k n → α × β → Fin d → ℂ)
    (U : Matrix (α × β → G) (CouplingLabels full Λ W k n) ℂ)
    (hU : ∀ g f, U g f = τ (multiCharacter χ (p f) g : K))
    (hscalar : ∀ f, τ (ζ ^ (globalResidue l (fun i => q i (p f i))).val) =
      Complex.exp (couplingPhase S Q s f).1)
    (hdir : ∀ f, (couplingPhase S Q s f).2 = globalDirection τ v (z f))
    (hcol : ∀ y a x, C (e.symm (y,a))
      (rightIndex (RetainedBox full m L) (↥full → Λ) W (Fin k → Fin n) x) =
      ((1 : Matrix (RetainedBox full m L) (RetainedBox full m L) ℂ) ⊗ₖ U) y x *
        tensorJetColumn J (z x.2) a)
    (hcost : Fintype.card (α × β) * d * (L + full.card * (m-1)) *
      Fintype.card ((RetainedBox full m L × (α × β → G)) × (α × β → JetIndex d J)) ≤ J * r) :
    CouplingChart τ ((globalJet full m L J v χ ζ q l).submatrix e e)
      full m L C D S Q s r ε where
  G := α × β → G
  R := α × β
  α := ↥(allSelections α (β × Fin d))
  B := α × β → G
  d := d
  hd := hd
  J := J
  hj := hj
  v := v
  w := multiJetWord pattern
  hw := multiJetWord_length pattern
  χ := multiCharacter χ
  hχ := multiCharacter_injective χ hχ
  μ := fun _ g => ζ ^ (globalResidue l (fun i => q i (g i))).val
  p := p
  U := U
  z := z
  e := e
  hU := hU
  hμ := fun _ f => hscalar f
  hq := fun f => (hdir f).trans (globalDirection_word τ v (z f))
  column := hcol
  cost := hcost
  rounding := by
    intro i j
    simp only [Matrix.submatrix_apply, globalJet, sub_self, norm_zero]
    exact hε

theorem globalPassiveConjugation {Y I : Type} [Fintype Y] [DecidableEq Y]
    [Fintype I] [DecidableEq I] {H : ℕ}
    (full : Finset σ) (m L : ℕ)
    (S : Finset (Finset (Fin k))) (Q : ↥S → W → (↥full → Λ) → ℂ × (σ → ℂ))
    (s : Finset (Fin k)) (e : X ≃ Fin H × Y)
    (f : CouplingColumns full m L Λ W k n ≃ Fin H × Y)
    (U V : Matrix (Fin H) (Fin H) ℂ)
    (g : I ≃ CouplingLabels full Λ W k n)
    (C : Matrix X (RetainedBox full m L × I) ℂ)
    (D : Matrix (RetainedBox full m L × I) X ℂ)
    (B : I → Matrix (RetainedBox full m L) (RetainedBox full m L) ℂ)
    (hb : ∀ i, B i = phaseAction full m L (couplingPhase S Q s (g i))) :
    let a := rightIndex (RetainedBox full m L) (↥full → Λ) W (Fin k → Fin n)
    let b := (Equiv.refl (RetainedBox full m L)).prodCongr g
    C = (passiveTransport e f U).submatrix id (b.trans a) →
    D = (passiveTransport f e V).submatrix (b.trans a) id →
    C * Matrix.blockDiagonal B * D =
      passiveTransport e f U *
        selectionAlphabet n S Q (spectatorAction W (labelAction full m L)) (Sum.inr s) *
        passiveTransport f e V := by
  intro a b hc hd
  let A := selectionAlphabet n S Q (spectatorAction W (labelAction full m L)) (Sum.inr s)
  have he : A.submatrix (b.trans a) (b.trans a) = Matrix.blockDiagonal B := by
    change (A.submatrix a a).submatrix b b = _
    unfold A a
    rw [rightAlphabet full m L S Q s]
    ext ⟨x,i⟩ ⟨y,j⟩ : 1
    by_cases h : i = j
    · subst j
      simp [b, Matrix.blockDiagonal_apply, hb, couplingPhase]
    · simp [b, Matrix.blockDiagonal_apply, h, Ne.symm h]
  change _ = (passiveTransport e f U * A * passiveTransport f e V).submatrix id id
  rw [Spectral.gaugeSubmatrixMul id (b.trans a) id,
    Spectral.gaugeSubmatrixMul id (b.trans a) (b.trans a), he, hc, hd]

end Q484.Smooth
