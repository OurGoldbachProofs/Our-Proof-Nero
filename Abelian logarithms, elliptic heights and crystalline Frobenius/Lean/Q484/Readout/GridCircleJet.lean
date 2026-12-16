import Q484.Readout.CircleJet
import Q484.FourierCut.GridBalls
import Q484.FourierCut.FlattenOne

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Main Q484.FourierCut Q484.Tubes

set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

variable {K F : Type} [Field K] [Algebra K ℂ] [Field F] {A : AbelianVariety K}
    {E : VectorExtension A} {σ : Type} [Fintype σ] {n N : ℕ} [NeZero N]
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)

local notation "D" => Fintype.card (Fin 1 × Letter (Fin n))

theorem grid_circle_jet (ψ : F →+* ℂ) (q : MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) F)
    (v : Fin D → Fin D → ℂ) (i₀ : Fin D) (idx : Option (Fin n) → Fin n ↪ Fin D)
    (h₀ : ∀ z : Fin D → ℂ, (∑ j, z j • v j)
      (Fintype.equivFin (Fin 1 × Letter (Fin n)) (0, .inl ())) = z i₀)
    (hl : ∀ (z : Fin D → ℂ) j, gridComplexLift e t u (0 : Fin 1) j (∑ i, z i • v i) =
      (fun i => z (idx j i)))
    {S : Set (Fin D → ℝ)} {eta rho W r R : ℝ}
    (hg : generatorBalls (gridGenerators (E := E) exp e t u C) S eta rho W)
    (x : FullGrid (Fin n) N) (heta : 0 < eta)
    (hx : 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N x)) Sᶜ) (hW : 1 ≤ W)
    (hr : 0 < r) (hrR : r < R)
    (hv : ∀ z : Fin D → ℂ, ‖z‖ < R → ‖∑ j, z j • v j‖ ≤ rho)
    (z : (Fin D → ℂ) → Unit ⊕ (Option (Fin n) × σ) → ℂ)
    (hz₀ : ∀ w, (∀ i, ‖w i‖ = 1) → z w (.inl ()) = (x.1.val : ℂ) / N + (r : ℂ) * w i₀)
    (hz : ∀ w, (∀ i, ‖w i‖ = 1) → ∀ j i, z w (.inr (j,i)) =
      sectionAt C (C.coord i) (exp (t.symm (gridLog e t u x j)) +
        exp (t.symm (fun k => (r : ℂ) * w (idx j k)))))
    (a : (Fin D → ℕ) → ℂ)
    (ha : ∀ w : Fin D → ℂ, (∀ i, ‖w i‖ = 1) →
      HasSum (fun k => a k * (r : ℂ) ^ (∑ i, k i) * ∏ i, w i ^ k i)
        (MvPolynomial.eval (z w) (MvPolynomial.map ψ q)))
    (m : Fin D → ℕ) :
    holoMultiDeriv v m (conjugatePolynomial ψ q (gridGenerators (E := E) exp e t u C))
      (fun i => (Q484.FourierCut.gridPoint (flattenOne n N x) i : ℂ)) /
        (∏ i, ((m i).factorial : ℂ)) = a m := by
  refine generator_circle ψ q _ v hg _ (lt_of_lt_of_le (by linarith : eta < 3 * eta) hx)
    hW hr hrR hv a ?_ m
  intro w hw
  let p := fun i => (Q484.FourierCut.gridPoint (flattenOne n N x) i : ℂ)
  let y := ∑ j, ((r : ℂ) * w j) • v j
  have he : gridGenerators (E := E) exp e t u C (p + y) = z w := by
    funext l
    rcases l with ⟨⟩ | ⟨j,i⟩
    · change (p + y) (Fintype.equivFin (Fin 1 × Letter (Fin n)) (0,.inl ())) = _
      rw [hz₀ w hw, Pi.add_apply, show y (Fintype.equivFin (Fin 1 × Letter (Fin n)) (0,.inl ())) = (r : ℂ) * w i₀ from h₀ (fun j => (r : ℂ) * w j)]
      simp only [p, Q484.FourierCut.gridPoint, flattenOne_apply, fullGridFlatten_index, fullGridEquiv_inl]
      push_cast
      <;> rfl
    · let M := gridComplexLift e t u (0 : Fin 1) j
      have hc : chartCoordinates (E := E) exp t C 0 M (p + y) i =
          sectionAt C (C.coord i) (0 + exp (t.symm (M (p + y)))) := by
        unfold chartCoordinates sectionAt
        split <;> rfl
      have hp : M p = gridLog e t u x j :=
        gridComplexLift_gridPoint e t u (fun _ : Fin 1 => x) 0 j
      have hy : M y = (fun k => (r : ℂ) * w (idx j k)) :=
        hl (fun i => (r : ℂ) * w i) j
      change chartCoordinates (E := E) exp t C 0 M (p + y) i = _
      rw [hz w hw, hc, zero_add, map_add M, hp, hy, map_add, map_add]
  change HasSum _ (MvPolynomial.eval (gridGenerators (E := E) exp e t u C (p + y)) (MvPolynomial.map ψ q))
  rw [he]
  exact ha w hw

theorem circle_direction_bound {d : ℕ} (v : Fin d → Fin d → ℂ) {R rho : ℝ}
    (h : R * (∑ j, ‖v j‖) ≤ rho) (z : Fin d → ℂ) (hz : ‖z‖ < R) :
    ‖∑ j, z j • v j‖ ≤ rho := by
  refine (norm_sum_le _ _).trans (le_trans ?_ h)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm z j).trans hz.le) (norm_nonneg _)

end Q484.Readout




