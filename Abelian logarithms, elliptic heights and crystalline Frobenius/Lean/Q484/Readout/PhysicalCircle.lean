import Q484.Readout.ShrinkPresentation
import Q484.Readout.GridCircleJet
import Q484.Readout.KeepTube

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Main Q484.FourierCut Q484.Tubes Q484.Spread

set_option maxHeartbeats 5800000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

variable {K F : Type} [Field K] [Algebra K ℂ] [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {σ : Type} [Fintype σ] {n N : ℕ} [NeZero N]
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)

local notation "D" => Fintype.card (Fin 1 × Letter (Fin n))

theorem physical_circle_jet (c : E.parameters (Fin n)) (good : chartGood c)
    (hexp : complexExponential E exp)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (ψ : F →ₐ[K] ℂ) (q : MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) F)
    (v : Fin D → Fin D → ℂ) (i₀ : Fin D) (idx : Option (Fin n) → Fin n ↪ Fin D)
    (rad : FullGrid (Fin n) N → (F →+* ℂ) → ℝ)
    (z : FullGrid (Fin n) N → (F →+* ℂ) → (Fin D → ℂ) → Unit ⊕ (Option (Fin n) × σ) → ℂ)
    (hd : gridDirections (E := E) C c good Q label idx rad z)
    (x y : FullGrid (Fin n) N) (hk : chartKeep C Q label x) (hy : y.1 = x.1)
    (hr : 0 < rad x ψ.toRingHom)
    (h0 : ∀ w, (∀ j, ‖w j‖ = 1) → z x ψ.toRingHom w (.inl ()) =
      (x.1.val : ℂ) / N + (rad x ψ.toRingHom : ℂ) * w i₀)
    (a : (Fin D → ℕ) → F)
    (ha : ∀ w : Fin D → ℂ, (∀ i, ‖w i‖ = 1) →
      HasSum (fun k => ψ (a k) * (rad x ψ.toRingHom : ℂ) ^ (∑ i, k i) * ∏ i, w i ^ k i)
        (MvPolynomial.eval (z x ψ.toRingHom w) (MvPolynomial.map ψ.toRingHom q)))
    {S : Set (Fin D → ℝ)} {eta ρ W : ℝ}
    (heta : 0 < eta) (hρ : 0 < ρ) (hW : 1 ≤ W)
    (hx : 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N y)) Sᶜ) :
    let t := baseCoordinates ℂ c good
    (∀ j, restrictPoints E.total (embeddingArrow ψ) (gridBlock Q label x j) =
      exp (t.symm (gridLog e t u y j))) →
    (∀ z : Fin D → ℂ, (∑ j, z j • v j)
      (Fintype.equivFin (Fin 1 × Letter (Fin n)) (0, .inl ())) = z i₀) →
    (∀ (z : Fin D → ℂ) j, gridComplexLift e t u (0 : Fin 1) j (∑ i, z i • v i) =
      (fun i => z (idx j i))) →
    generatorBalls (gridGenerators (E := E) exp e t u C) S eta ρ W →
    ∀ m : Fin D → ℕ,
    holoMultiDeriv v m (conjugatePolynomial ψ.toRingHom q (gridGenerators (E := E) exp e t u C))
      (fun i => (Q484.FourierCut.gridPoint (flattenOne n N y) i : ℂ)) /
        (∏ i, ((m i).factorial : ℂ)) = ψ (a m) := by
  intro t hxy h₀ hl hg m
  obtain ⟨R,hR,ht⟩ := keepTube C c good Q label x hk ψ exp hexp
  let V := ∑ j, ‖v j‖
  have hv : 0 ≤ V := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let T := ρ / (V + 1)
  have hT : 0 < T := by unfold T; positivity
  have htv : T * V ≤ ρ := by
    have hpos : 0 < V + 1 := by positivity
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : V ≤ V + 1) hT.le).trans_eq
      (div_mul_cancel₀ ρ hpos.ne')
  obtain ⟨s,hs,hst⟩ := exists_between (lt_min hT hR)
  let Z : (Fin D → ℂ) → Unit ⊕ (Option (Fin n) × σ) → ℂ := fun w =>
    Sum.elim (fun _ => (y.1.val : ℂ) / N + (s : ℂ) * w i₀)
      (fun p => sectionAt C (C.coord p.2) (exp (t.symm (gridLog e t u y p.1)) +
        exp (t.symm (fun k => (s : ℂ) * w (idx p.1 k)))))
  refine grid_circle_jet exp e t u C ψ.toRingHom q v i₀ idx h₀ hl hg y heta hx hW hs
    (lt_min_iff.mp hst).1 (circle_direction_bound v htv) Z (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun k => ψ (a k)) ?_ m
  intro w hw
  refine shrinkPresentation C c good Q label i₀ idx rad z hd x hk ψ.toRingHom hr h0 q a ha s w (Z w) ?_ ?_
  · change (y.1.val : ℂ) / N + (s : ℂ) * w i₀ = _
    rw [hy]
  · intro j i
    have hsmall : ‖fun k => (s : ℂ) * w (idx j k)‖ < R := by
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hs.le).mpr ?_) (lt_min_iff.mp hst).2
      intro k
      simp [norm_mul, hw, abs_of_pos hs]
    have hh := ht j i _ hsmall
    rw [hxy j] at hh
    exact hh

end Q484.Readout
