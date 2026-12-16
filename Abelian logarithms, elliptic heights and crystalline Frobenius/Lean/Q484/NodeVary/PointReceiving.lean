import Q484.NodeVary.GridPointScale
import Q484.ReceivingFull.ReceivingScales
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Q484.AddChange Q484.ReceivingFull
open scoped CategoryTheory.MonObj
namespace Q484.NodeVary
open Filter Q484.Scales Q484.Local Q484.Division Q484.Smooth Q484.Readout MvPolynomial
open scoped Classical

set_option maxHeartbeats 1000000
set_option pp.maxSteps 120

theorem pointReceiving {K I J : Type} [Field K] [NumberField K] [Fintype I] [Fintype J]
    {V : AbelianVariety K} (E : VectorExtension V)
    (emb : V.variety.left ⟶ space I K) [IsClosedImmersion emb]
    (he : emb ≫ projection I K = V.variety.hom)
    (i : I) {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base J)
    (hU : E.projection.left ⁻¹ᵁ (emb ⁻¹ᵁ U K i) = C.U)
    (hsil : SilvermanHeight (K := K) V)
    {m D : ℕ → ℕ} (scale : PaperScale m D)
    {a z b : ℝ} (ha : 0 < a) (hz : 65 ≤ z)
    (k n l p g height c b₀ e₁ : ℕ) (hb : 3*(((g:ℝ)+5)*z)+1 ≤ b)
    (B H₀ G radius δ Hw E₀ : ℝ) (hδ : 0 < δ) (hd1 : δ ≤ 1)
    (d₀ d w e : ℕ) (hd₀ : k+75 ≤ d₀) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let P := precision a (m i) (D i)
    let t := ⌈R^31⌉₊^2
    let order := m i * ⌈R⌉₊^(k+65)
    let M := ⌈precision 0 (m i) (D i) * R^((d₀+1 : ℕ) : ℝ)⌉₊
    let deg := d*(M+1)
    let bits := deg*(Fintype.card (Unit ⊕ (Option (Fin n) × J)) + w*⌈Real.logb 2 R⌉₊)+1+M/2+1
    ∀ [NeZero (m i^k)] (F : Type) [Field F] [NumberField F] [Algebra K F],
      (Module.finrank ℚ F:ℝ) + rootDiscr F ≤ B*(m i:ℝ)^e₁ →
    ∀ (label : (Fin n → ZMod (m i^k)) →+ fieldRows E.total F) (r : ℝ), r ≤ (m i : ℝ)*R^e →
    let Hpoint := R^z
    0 ≤ Hpoint ∧
    (∀ x (hx : chartKeep C 0 label x), jointEnvelope (K := F)
      (fun v => ∃ j u, sectionValue C.U (C.coord u)
        (gridBlock 0 label x j).toMul.left (hx j) = v) Hpoint) ∧
    let Hq := (bits : ℝ)*Real.log 2 + Real.log (max 1 (Real.exp (A*M)*Real.exp r+2))
    Ready F J n (m i^k) l p g t height c (m i) order deg b₀ ⌊R^20⌋₊ bits
        H₀ G radius δ Hq Hw Hpoint ((m i:ℝ)*R^E₀) P (P*R^b) ∧
    ∀ {U : Type} [Algebra K ℂ]
      (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × J)) F), (∀ u, (q u).totalDegree ≤ deg) →
      (∀ (ψ : F →+* ℂ) u j, ‖ψ ((q u).coeff j)‖ ≤ Real.exp Hq) →
      (discCutoff bits deg order radius δ (2*P) : ℝ) ≤ P*R^d₀ ∧
      (∀ u, ((q u).totalDegree : ℝ) ≤ P*R^d₀) ∧
      ∀ (ψ : F →ₐ[K] ℂ) u, simplexMass (MvPolynomial.map ψ.toRingHom (q u)) ≤
        (2 : ℝ)^(P*R^d₀) := by
  filter_upwards [gridPointScale E emb he i C hU 0 hsil n scale k hz,
    receiving_scales scale ha (by linarith : 64 ≤ z) J k n l p g height c b₀ e₁ hb
      B H₀ G radius δ Hw E₀ hδ hd1 d₀ d w e hd₀ A hA] with r hp hs
  intro R P t order M deg bits inst F _ _ _ hf label r₀ hr₀ Hpoint
  have hR : 0 < R := smoothR_pos _
  refine ⟨(Real.rpow_pos_of_pos hR z).le, hp F 0 label (by rw [smul_zero, map_zero]), ?_⟩
  obtain ⟨ready,hall⟩ := hs F hf r₀ Hpoint hr₀ le_rfl
  refine ⟨ready,?_⟩
  intro U _ q hd hpA
  exact hall (K := K) q hd hpA

#print axioms pointReceiving
end Q484.NodeVary

