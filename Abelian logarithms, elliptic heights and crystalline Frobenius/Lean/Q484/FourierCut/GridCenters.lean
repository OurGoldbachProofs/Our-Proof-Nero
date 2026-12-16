import Q484.FourierCut.GridPoles
import Q484.FourierCut.GridFrame
import Q484.FourierCut.Subsite
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.FourierCut
open Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}

variable {Idx : Type} [Fintype Idx]
open Q484.Scales

theorem good_grid_centers
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n p : ℕ} {σ : Type} [Fintype σ]
    : ∀ (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : Fin p → (A.variety.left ⟶ space Idx K)) (i : Fin p → Idx)
    (hi : ∀ j, f j ⁻¹ᵁ U K (i j) ≠ ⊥)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ) (j₀ : Fin p)
    (hC : (E.projection.left ≫ f j₀) ⁻¹ᵁ U K (i j₀) ≤ C.U)
    {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k),
    ∃ (B : ℝ) (r : ℕ), 1 ≤ B ∧ ∀ᶠ b : ℕ in atTop, ∀ᶠ l in atTop,
      let N := m l ^ k
      let eta := 8 * (smoothR (m l)^b)⁻¹
      0 < N ∧ 0 < eta ∧ eta ≤ 1 ∧ ∀ [NeZero N],
      ∃ bad : Finset (FullGrid (Fin n) N),
        bad.card * ⌊smoothR (m l)⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n) N) ∧
        ∀ x ∉ bad, ∀ a,
          (∀ j, eta ≤ projectiveNorm (projectPoint E (f j)
            (exp (t.symm (gridLog e t u x a)))) (i j)) ∧
          ∀ z, ‖sectionAt C (C.coord z)
            (exp (t.symm (gridLog e t u x a)) + exp (t.symm 0))‖ ≤ B * (eta ^ r)⁻¹ := by
  intro e t u f i hi base C j₀ hC m D h k hk
  classical
  choose B r hB hb using fun a => projective_grid_center e t u C hexp
    (E.projection.left ≫ f j₀) (i j₀) hC a
  obtain ⟨T,hT⟩ := (Set.finite_range B).bddAbove
  obtain ⟨s,hs'⟩ := (Set.finite_range r).bddAbove
  refine ⟨T,s,(hB none).trans (hT (Set.mem_range_self none)),?_⟩
  filter_upwards [grid_poles hexp hs e t u f i hi h hk] with b h₁
  filter_upwards [h₁] with l h₂
  intro N eta
  obtain ⟨hn,heta,hle,hh⟩ := h₂
  refine ⟨hn,heta,hle,?_⟩
  intro inst
  obtain ⟨bad,S,hcard,hsep,hbox,hf⟩ := hh
  refine ⟨bad,hcard,?_⟩
  intro x hx a
  have hd : 0 < Fintype.card (Fin 1 × Letter (Fin n)) := by rw [flattenOne_dim]; omega
  have hsub (j : Fin p) := subsite hd heta heta (hsep x hx) hbox
    (fun y => projectiveNorm (projectPoint E (f j)
      (exp (t.symm (gridComplexLift e t u (0 : Fin 1) a (complexify y))))) (i j))
    (fun y hy => hf y hy a j)
  constructor
  · intro j
    have hp := (hsub j).2
    change eta ≤ projectiveNorm (projectPoint E (f j) (exp (t.symm
      (gridComplexLift e t u (0 : Fin 1) a
        (fun v => (gridPoint (fullGridFlatten (Fin n) N 1 (fun _ => x)) v : ℂ)))))) (i j) at hp
    rw [gridComplexLift_gridPoint] at hp
    exact hp
  intro z
  refine (hb a eta eta heta heta hle x (hsub j₀).1 z).trans ?_
  exact mul_le_mul (hT (Set.mem_range_self a))
    (by
      rw [← one_div, ← one_div (eta ^ s)]
      exact one_div_le_one_div_of_le (pow_pos heta s)
        (pow_le_pow_of_le_one heta.le hle (hs' (Set.mem_range_self a)))) (by positivity) (zero_le_one.trans ((hB a).trans (hT (Set.mem_range_self a))))

end Q484.FourierCut

