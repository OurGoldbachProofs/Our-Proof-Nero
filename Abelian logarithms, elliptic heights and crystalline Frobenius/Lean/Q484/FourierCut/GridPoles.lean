import Q484.FourierCut.LiftCount
import Q484.FourierCut.GridLiftOnto
import Q484.FourierCut.OptionSites
import Q484.FourierCut.GridMargin
import Q484.FourierCut.FlattenOne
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

theorem grid_poles
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n p : ℕ}
    : ∀ (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : Fin p → (A.variety.left ⟶ space Idx K)) (i : Fin p → Idx)
    (hi : ∀ j, f j ⁻¹ᵁ U K (i j) ≠ ⊥)
    {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k),
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    ∀ᶠ b : ℕ in atTop, ∀ᶠ l in atTop,
      let N := m l ^ k
      let eta := 8 * (smoothR (m l)^b)⁻¹
      0 < N ∧ 0 < eta ∧ eta ≤ 1 ∧ ∀ [NeZero N],
      ∃ (bad : Finset (FullGrid (Fin n) N)) (S : Set (Fin d → ℝ)),
        bad.card * ⌊smoothR (m l)⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n) N) ∧
        (∀ x ∉ bad, 3 * eta ≤ Metric.infDist (gridPoint (flattenOne n N x)) Sᶜ) ∧
        (∀ y ∈ S, ∀ r, eta ≤ y r ∧ y r ≤ 1 - eta) ∧
        ∀ y ∈ S, ∀ a j, eta ≤ projectiveNorm (projectPoint E (f j)
          (exp (t.symm (gridComplexLift e t u (0 : Fin 1) a (complexify y))))) (i j) := by
  intro e t u f i hi m D h k hk
  intro d
  have hd : 0 < d := by unfold d; rw [flattenOne_dim]; omega
  let F := fun (a : Option (Fin n)) (j : Fin p) (y : Fin d → ℝ) =>
    projectiveNorm (projectPoint E (f j)
      (exp (t.symm (gridComplexLift e t u (0 : Fin 1) a (complexify y))))) (i j)
  obtain ⟨c,T,hc,_,hh⟩ := option_site_geometry F hd (fun a j =>
    lift_projective_count hexp hs t hd _ (gridComplexLift_surjective e t u (0 : Fin 1) a)
      (f j) (i j) (hi j))
  filter_upwards [grid_margin h d ((n+1)*p) k hk c T hc] with b hb
  filter_upwards [hb] with l hl
  obtain ⟨W,Z,hn,hw,ht,he,hm,heta,hle,_,hz,hcap,hscale⟩ := hl
  intro N eta
  refine ⟨hn,heta,hle,?_⟩
  intro inst
  obtain ⟨s,S,hcard,hsep,hbox,hf⟩ := hh N W eta hn hw ht he hm Z _ eta heta hz hcap hscale
  let q := flattenOne n N
  refine ⟨s.map q.symm.toEmbedding,S,?_,?_,hbox,hf⟩
  · rw [Finset.card_map, Fintype.card_congr q]
    exact hcard
  intro x hx
  apply hsep
  intro hx'
  exact hx (Finset.mem_map.mpr ⟨q x,hx',q.symm_apply_apply x⟩)

end Q484.FourierCut
