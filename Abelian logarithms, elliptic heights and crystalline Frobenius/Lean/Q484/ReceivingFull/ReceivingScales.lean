import Q484.ReceivingFull.EventuallyReady
import Q484.ReceivingFull.TowerCandidate

namespace Q484.ReceivingFull
open Filter Q484.Scales Q484.Local Q484.Division Q484.Smooth Q484.Readout MvPolynomial
open scoped Classical

set_option maxHeartbeats 1000000
set_option pp.maxSteps 120

theorem receiving_scales {m D : ℕ → ℕ} (scale : PaperScale m D)
    {a z b : ℝ} (ha : 0 < a) (hz : 64 ≤ z) (J : Type) [Fintype J]
    (k n l p g height c b₀ e₁ : ℕ) (hb : 3*(((g:ℝ)+5)*z)+1 ≤ b)
    (B H₀ G radius δ Hw E : ℝ) (hδ : 0 < δ) (hd1 : δ ≤ 1)
    (d₀ d w e : ℕ) (hd₀ : k+75 ≤ d₀) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let P := precision a (m i) (D i)
    let t := ⌈R^31⌉₊^2
    let order := m i * ⌈R⌉₊^(k+65)
    let M := ⌈precision 0 (m i) (D i) * R^((d₀+1 : ℕ) : ℝ)⌉₊
    let deg := d*(M+1)
    let bits := deg*(Fintype.card (Unit ⊕ (Option (Fin n) × J)) + w*⌈Real.logb 2 R⌉₊)+1+M/2+1
    ∀ [NeZero (m i^k)] (F : Type) [Field F] [NumberField F],
      (Module.finrank ℚ F:ℝ) + rootDiscr F ≤ B*(m i:ℝ)^e₁ →
    ∀ (r Hpoint : ℝ), r ≤ (m i : ℝ)*R^e → Hpoint ≤ R^z →
    let Hq := (bits : ℝ)*Real.log 2 + Real.log (max 1 (Real.exp (A*M)*Real.exp r+2))
    Ready F J n (m i^k) l p g t height c (m i) order deg b₀ ⌊R^20⌋₊ bits
        H₀ G radius δ Hq Hw Hpoint ((m i:ℝ)*R^E) P (P*R^b) ∧
    ∀ {K U : Type} [Field K] [Algebra K F] [Algebra K ℂ]
      (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × J)) F), (∀ u, (q u).totalDegree ≤ deg) →
      (∀ (ψ : F →+* ℂ) u j, ‖ψ ((q u).coeff j)‖ ≤ Real.exp Hq) →
      (discCutoff bits deg order radius δ (2*P) : ℝ) ≤ P*R^d₀ ∧
      (∀ u, ((q u).totalDegree : ℝ) ≤ P*R^d₀) ∧
      ∀ (ψ : F →ₐ[K] ℂ) u, simplexMass (MvPolynomial.map ψ.toRingHom (q u)) ≤
        (2 : ℝ)^(P*R^d₀) := by
  filter_upwards [eventually_ready scale ha hz J k n l p g height c b₀ e₁ hb B H₀ G radius δ Hw E hδ hd1,
    tower_candidate (V := Unit ⊕ (Option (Fin n) × J)) scale ha k d₀ d w e hd₀ A radius δ hA hδ hd1]
    with i hready hcand
  intro R P t order M deg bits inst F _ _ hf r Hpoint hr hpoint Hq
  obtain ⟨hbits,horder,hdeg,hq,hall⟩ := hcand r hr
  refine ⟨hready F hf bits deg Hq Hpoint hbits horder hdeg hq hpoint, ?_⟩
  intro K U _ _ _ q hd hpA
  exact hall (K := K) q hd hpA

#print axioms receiving_scales
end Q484.ReceivingFull
