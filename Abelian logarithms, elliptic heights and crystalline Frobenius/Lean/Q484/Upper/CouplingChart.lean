import Q484.Upper.RightLetter

namespace Q484.Upper
open Q484.Smooth Q484.Compression
open scoped Kronecker

set_option maxHeartbeats 7200000
set_option maxRecDepth 4096

variable {σ Λ W X K : Type} [Field K] [CharZero K]
  [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ] [Fintype W] [DecidableEq W]
  [Fintype X] [DecidableEq X] {k N : ℕ} [NeZero N]

abbrev CouplingColumns (full : Finset σ) (m L : ℕ) (Λ W : Type) (k N : ℕ) :=
  ((RetainedBox full m L × (↥full → Λ)) × W) × (Fin k → Fin N)

abbrev CouplingLabels (full : Finset σ) (Λ W : Type) (k N : ℕ) :=
  (↥full → Λ) × W × (Fin k → Fin N)

noncomputable def couplingPhase {full : Finset σ} (S : Finset (Finset (Fin k)))
    (q : ↥S → W → (↥full → Λ) → ℂ × (σ → ℂ)) (s : Finset (Fin k))
    (f : CouplingLabels full Λ W k N) :=
  signedPhase (fun x => ∑ c : ↥S, (∏ j ∈ c.val, x j) • q c) s
    (fun r => (f.2.2 r).val) f.2.1 f.1

structure CouplingChart (τ : K →+* ℂ) (Z : Matrix X X K) (full : Finset σ) (m L : ℕ)
    (C : Matrix X (CouplingColumns full m L Λ W k N) ℂ)
    (_D : Matrix (CouplingColumns full m L Λ W k N) X ℂ)
    (S : Finset (Finset (Fin k))) (q : ↥S → W → (↥full → Λ) → ℂ × (σ → ℂ))
    (s : Finset (Fin k)) (r : ℕ) (ε : ℝ) where
  G : Type
  [groupG : Group G]
  [finG : Fintype G]
  [decG : DecidableEq G]
  R : Type
  [finR : Fintype R]
  [decR : DecidableEq R]
  α : Type
  [finα : Fintype α]
  B : Type
  [finB : Fintype B]
  d : ℕ
  hd : 0 < d
  J : ℕ
  hj : 0 < J
  v : α → σ → K
  w : α → R → List (Fin d)
  hw : ∀ i j, (w i j).length ≤ 1
  χ : B → G →* Kˣ
  hχ : Function.Injective χ
  μ : RetainedBox full m L → B → K
  p : CouplingLabels full Λ W k N → B
  U : Matrix G (CouplingLabels full Λ W k N) ℂ
  z : CouplingLabels full Λ W k N → R → Fin d → ℂ
  e : X ≃ (RetainedBox full m L × G) × (R → JetIndex d J)
  hU : ∀ g f, U g f = τ (χ (p f) g : K)
  hμ : ∀ a f, τ (μ a (p f)) = Complex.exp (couplingPhase S q s f).1
  hq : ∀ f, (couplingPhase S q s f).2 =
    ∑ i, (∏ j, ((w i j).map (z f j)).prod) • (fun j => τ (v i j))
  column : ∀ y a x, C (e.symm (y,a))
    (rightIndex (RetainedBox full m L) (↥full → Λ) W (Fin k → Fin N) x) =
      ((1 : Matrix (RetainedBox full m L) (RetainedBox full m L) ℂ) ⊗ₖ U) y x *
        tensorJetColumn J (z x.2) a
  cost : Fintype.card R * d * (L + full.card * (m-1)) *
    Fintype.card ((RetainedBox full m L × G) × (R → JetIndex d J)) ≤ J * r
  rounding : ∀ i j, ‖τ (Z i j) - τ (jetLetter full m L J v w χ μ (e i) (e j))‖ ≤ ε

theorem CouplingChart.approx {τ : K →+* ℂ} {Z : Matrix X X K} {full : Finset σ} {m L : ℕ}
    {C : Matrix X (CouplingColumns full m L Λ W k N) ℂ}
    {D : Matrix (CouplingColumns full m L Λ W k N) X ℂ}
    {S : Finset (Finset (Fin k))} {q : ↥S → W → (↥full → Λ) → ℂ × (σ → ℂ)}
    {s : Finset (Fin k)} {r : ℕ} {ε : ℝ}
    (h : CouplingChart τ Z full m L C D S q s r ε) (hcd : C * D = 1) :
    ∃ L₀ E : Matrix X X ℂ, Z.map τ =
      C * selectionAlphabet N S q (spectatorAction W (labelAction full m L)) (Sum.inr s) * D
        + L₀ + E ∧ L₀.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  letI := h.groupG
  letI := h.finG
  letI := h.decG
  letI := h.finR
  letI := h.decR
  letI := h.finα
  letI := h.finB
  exact rightLetter (N := N) τ h.hd full m L h.J h.v h.w h.hw h.χ h.hχ h.μ S q s
    h.p h.U h.z h.e C D Z h.hU h.hμ h.hq hcd h.column h.hj h.cost h.rounding

end Q484.Upper
