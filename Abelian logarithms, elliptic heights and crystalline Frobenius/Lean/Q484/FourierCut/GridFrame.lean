import Q484.FourierCut.ProjectiveBalls
import Q484.FourierCut.GridLift
import Q484.Readout.SectionFlow

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.FourierCut
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout Q484.Tubes
open Q484.Projection.ProjectiveChart Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : VectorExtension A} {σ : Type} [Fintype σ] {n N : ℕ} [NeZero N]
  {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
  (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
  (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
  (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
  {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)

theorem grid_center_bound {d : ℕ} (M : (Fin d → ℂ) →L[ℂ] (Fin n → ℂ))
    {Ω : Set (Fin d → ℝ)} {margin radius W : ℝ}
    (hb : generatorBalls (chartCoordinates (E := E) exp t C 0 M) Ω margin radius W)
    (hr : 0 ≤ radius) (x : FullGrid (Fin n) N) (j : Option (Fin n))
    (v : Fin d → ℝ) (hv : margin < Metric.infDist v Ωᶜ)
    (hm : M (fun l => (v l : ℂ)) = gridLog e t u x j) :
    ∀ i, ‖sectionAt C (C.coord i)
      (exp (t.symm (gridLog e t u x j)) + exp (t.symm 0))‖ ≤ W := by
  intro i
  have h := (hb v hv).2 _ (Metric.mem_closedBall_self hr) i
  have he (z : Fin d → ℂ) : chartCoordinates (E := E) exp t C 0 M z i =
      sectionAt C (C.coord i) (0 + exp (t.symm (M z))) := by
    unfold chartCoordinates sectionAt
    split <;> rfl
  rw [he, hm, zero_add] at h
  rw [map_zero, map_zero, add_zero]
  exact h

theorem projective_grid_center (hexp : complexExponential E exp)
    {Idx : Type} [Fintype Idx] (f : E.total.left ⟶ space Idx K) (a : Idx)
    (hC : f ⁻¹ᵁ U K a ≤ C.U) (j : Option (Fin n)) :
    let M := gridComplexLift e t u (0 : Fin 1) j
    ∃ (B : ℝ) (k : ℕ), 1 ≤ B ∧ ∀ ε margin : ℝ, 0 < ε → 0 < margin → margin ≤ 1 →
      let pole := fun _ : Fin 1 => {v : Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℝ |
        projectiveNorm ((exp (t.symm (M (fun l => (v l : ℂ))))).toMul.left ≫ f) a < margin}
      ∀ {L : ℕ} [NeZero L] (x : FullGrid (Fin n) L),
      margin < Metric.infDist (gridPoint (fullGridFlatten (Fin n) L 1 (fun _ => x)))
        (siteDomain ε pole)ᶜ →
      ∀ i, ‖sectionAt C (C.coord i)
        (exp (t.symm (gridLog e t u x j)) + exp (t.symm 0))‖ ≤ B * (margin ^ k)⁻¹ := by
  intro M
  obtain ⟨B,k,hB,h⟩ := projective_chart_balls hexp t 0 M Fintype.card_pos f a C hC
  refine ⟨B,k,hB,?_⟩
  intro ε margin hε hm hle pole L _ x hx
  obtain ⟨hr,_,hb⟩ := h ε margin hε hm hle
  simp only [zero_add] at hb
  exact grid_center_bound (E := E) (exp := exp) e t u C M hb hr.le x j _ hx
    (gridComplexLift_gridPoint e t u (fun _ : Fin 1 => x) 0 j)

end Q484.FourierCut

