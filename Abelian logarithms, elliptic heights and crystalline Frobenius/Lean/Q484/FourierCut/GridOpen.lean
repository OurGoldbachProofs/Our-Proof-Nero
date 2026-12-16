import Q484.FourierCut.GridPoles
import Q484.FourierCut.Subsite

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.FourierCut
open Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main
open Q484.Arch Q484.TangentBase Q484.Scales

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
variable {Idx : Type} [Fintype Idx]

theorem grid_open
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n : ℕ}
    : ∀ (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : A.variety.left ⟶ space Idx K) (i : Idx) (hi : f ⁻¹ᵁ U K i ≠ ⊥)
    {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k),
    ∀ᶠ b : ℕ in atTop, ∀ᶠ l in atTop,
      let N := m l ^ k
      let eta := 8 * (smoothR (m l)^b)⁻¹
      0 < N ∧ 0 < eta ∧ eta ≤ 1 ∧ ∀ [NeZero N],
      ∃ bad : Finset (FullGrid (Fin n) N),
        bad.card * ⌊smoothR (m l)⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n) N) ∧
        ∀ x ∉ bad, ∀ a, eta ≤ projectiveNorm (projectPoint E f
          (exp (t.symm (gridLog e t u x a)))) i := by
  intro e t u f i hi m D h k hk
  filter_upwards [grid_poles hexp hs e t u (fun _ : Fin 1 => f) (fun _ => i)
    (fun _ => hi) h hk] with b hb
  filter_upwards [hb] with l hl
  intro N eta
  obtain ⟨hn,heta,hle,hh⟩ := hl
  refine ⟨hn,heta,hle,?_⟩
  intro inst
  obtain ⟨bad,S,hcard,hsep,hbox,hf⟩ := hh
  refine ⟨bad,hcard,?_⟩
  intro x hx a
  have hd : 0 < Fintype.card (Fin 1 × Letter (Fin n)) := by rw [flattenOne_dim]; omega
  have hp := (subsite hd heta heta (hsep x hx) hbox
    (fun y => projectiveNorm (projectPoint E f
      (exp (t.symm (gridComplexLift e t u (0 : Fin 1) a (complexify y))))) i)
    (fun y hy => hf y hy a 0)).2
  change eta ≤ projectiveNorm (projectPoint E f (exp (t.symm
    (gridComplexLift e t u (0 : Fin 1) a
      (fun v => (gridPoint (fullGridFlatten (Fin n) N 1 (fun _ => x)) v : ℂ)))))) i at hp
  rw [gridComplexLift_gridPoint] at hp
  exact hp

end Q484.FourierCut
