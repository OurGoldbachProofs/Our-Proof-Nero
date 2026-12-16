import Q484.Upper.RightJetError

namespace Q484.Upper
open Q484.Smooth Q484.Compression
open scoped Kronecker

set_option maxHeartbeats 6200000
set_option maxRecDepth 4096

theorem rightLetter {σ G R α K B Λ W X : Type} [Field K] [CharZero K] (τ : K →+* ℂ)
    [Fintype σ] [DecidableEq σ] [Group G] [Fintype G] [DecidableEq G]
    [Fintype Λ] [DecidableEq Λ] [Fintype W] [DecidableEq W]
    [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] [Fintype α] [Fintype B]
    {d N k : ℕ} [NeZero N] (hd : 0 < d) (full : Finset σ) (m L J : ℕ)
    (v : α → σ → K) (w : α → R → List (Fin d)) (hw : ∀ i r, (w i r).length ≤ 1)
    (χ : B → G →* Kˣ) (hχ : Function.Injective χ) (μ : RetainedBox full m L → B → K)
    (S : Finset (Finset (Fin k))) (q : ↥S → W → (↥full → Λ) → ℂ × (σ → ℂ))
    (s : Finset (Fin k)) :
    let A := RetainedBox full m L
    let F := (↥full → Λ) × W × (Fin k → Fin N)
    let Y := ((A × (↥full → Λ)) × W) × (Fin k → Fin N)
    let b := rightIndex A (↥full → Λ) W (Fin k → Fin N)
    let phase := fun f : F => signedPhase
      (fun x => ∑ c : ↥S, (∏ j ∈ c.val, x j) • q c) s (fun r => (f.2.2 r).val) f.2.1 f.1
    ∀ (p : F → B) (U : Matrix G F ℂ) (z : F → R → Fin d → ℂ)
      (e : X ≃ (A × G) × (R → JetIndex d J)) (C : Matrix X Y ℂ) (D : Matrix Y X ℂ)
      (Z : Matrix X X K) {δ : ℝ} {r : ℕ},
      (∀ g f, U g f = τ (χ (p f) g : K)) →
      (∀ a f, τ (μ a (p f)) = Complex.exp (phase f).1) →
      (∀ f, (phase f).2 = ∑ i, (∏ j, ((w i j).map (z f j)).prod) • (fun j => τ (v i j))) →
      C * D = 1 →
      (∀ y a x, C (e.symm (y,a)) (b x) = ((1 : Matrix A A ℂ) ⊗ₖ U) y x *
        tensorJetColumn J (z x.2) a) →
      0 < J →
      Fintype.card R * d * (L + full.card * (m-1)) *
        Fintype.card ((A × G) × (R → JetIndex d J)) ≤ J * r →
      (∀ i j, ‖τ (Z i j) - τ (jetLetter full m L J v w χ μ (e i) (e j))‖ ≤ δ) →
      ∃ L₀ E : Matrix X X ℂ, Z.map τ =
        C * selectionAlphabet N S q (spectatorAction W (labelAction full m L)) (Sum.inr s) * D
          + L₀ + E ∧ L₀.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ δ := by
  intro A F Y b phase p U z e C D Z δ r hU hμ hq hcd hC hj hs he
  have inv : C.submatrix e.symm b * D.submatrix b e.symm = 1 := by
    ext i j
    calc
      _ = (C * D) (e.symm i) (e.symm j) :=
        Fintype.sum_equiv b (fun k => C (e.symm i) (b k) * D (b k) (e.symm j))
          (fun k => C (e.symm i) k * D k (e.symm j)) (fun _ => rfl)
      _ = _ := by rw [hcd]; simp [Matrix.one_apply]
  obtain ⟨L₀,E,h,hl,hE⟩ := rightJetError τ hd full m L J v w hw χ hχ μ p U hU z phase
    hμ hq _ _ inv hC e Z hj hs he
  let P := selectionAlphabet N S q (spectatorAction W (labelAction full m L)) (Sum.inr s)
  have eq : P.submatrix b b = Matrix.blockDiagonal (fun f => phaseAction full m L (phase f)) :=
    rightAlphabet (N := N) full m L S q s
  rw [← eq, rightTransport] at h
  refine ⟨L₀,E,?_,hl,hE⟩
  rw [h]
  have cancel : ((C * P * D).submatrix e.symm e.symm).submatrix e e = C * P * D := by
    ext i j
    simp [Matrix.submatrix_apply]
  rw [cancel]

end Q484.Upper
