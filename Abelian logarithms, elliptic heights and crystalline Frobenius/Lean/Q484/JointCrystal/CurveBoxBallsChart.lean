import Q484.JointCrystal.CurveBoxBalls
import Q484.FourierCut.ProjectiveBalls
import Q484.FourierCut.Sublevel

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Readout Q484.Arch Q484.TangentBase Q484.Tubes
open Q484.Projection.ProjectiveChart Q484.FourierCut Metric
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem curveBoxPole.projective
    {F : Type} [Field F] [Algebra F ℂ] {A : AbelianVariety F}
    {E : VectorExtension A} {n d : ℕ} {Idx : Type} [Fintype Idx] {base : fieldSource F ⟶ E.total} {σ : Type} [Fintype σ]
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hx : complexExponential E exp)
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (b : fieldRows E.total ℂ) (M : (Fin d → ℂ) →L[ℂ] (Fin n → ℂ)) (hd : 0 < d)
    (e : E.total.left ⟶ space Idx F) (a : Idx)
    (C : RegularChart E.total base σ) (hC : e ⁻¹ᵁ U F a ≤ C.U) :
    curveBoxPole (chartCoordinates (E := E) exp u C b M)
      (fun x => projectiveNorm ((b + exp (u.symm (M (fun k => (x k : ℂ))))).toMul.left ≫ e) a) := by
  obtain ⟨B,r,hB,h⟩ := projective_chart_balls hx u b M hd e a C hC
  exact ⟨B,r,hB,fun t ht hle => (h t t ht ht hle).2.2⟩

theorem curveBoxPole.quotient {d : ℕ} {σ : Type} [Fintype σ]
    {δ : ℝ} (hδ : 0 < δ)
    (a : ℕ) (f g : (Fin d → ℂ) → σ → ℂ) (h : (Fin d → ℂ) → ℂ)
    (hh : AnalyticOnNhd ℂ h (cthickening δ (complexCube d)))
    (hg : ∀ i, AnalyticOnNhd ℂ (fun y => g y i) (cthickening δ (complexCube d)))
    (he : ∀ y ∈ cthickening δ (complexCube d), h y ≠ 0 → ∀ i, f y i = g y i / h y ^ a) :
    curveBoxPole f (fun x => ‖h (fun j => (x j : ℂ))‖) := by
  obtain ⟨B,_,hB,_,hu⟩ := sublevel_generators hδ a f g h hh hg he
  exact ⟨B,a,hB,fun t ht hle => (hu t t ht ht hle).2.2.1⟩

theorem curveBoxPole.cover {d p : ℕ} {σ : Type} [Fintype σ] (hd : 0 < d)
    (K : Fin p → Set (Fin d → ℂ)) (hk : ∀ i, IsCompact (K i))
    (hcover : complexCube d ⊆ ⋃ i, K i)
    (δ : Fin p → ℝ) (hδ : ∀ i, 0 < δ i)
    (a : Fin p → ℕ) (f : (Fin d → ℂ) → σ → ℂ)
    (g : Fin p → (Fin d → ℂ) → σ → ℂ) (h : Fin p → (Fin d → ℂ) → ℂ)
    (hh : ∀ i, AnalyticOnNhd ℂ (h i) (cthickening (δ i) (K i)))
    (hg : ∀ i j, AnalyticOnNhd ℂ (fun y => g i y j) (cthickening (δ i) (K i)))
    (he : ∀ i, ∀ y ∈ cthickening (δ i) (K i), h i y ≠ 0 →
      ∀ j, f y j = g i y j / h i y ^ a i)
    (pole : (Fin d → ℝ) → ℝ)
    (hle : ∀ i (x : Fin d → ℝ), (fun j => (x j : ℂ)) ∈ K i →
      pole x ≤ ‖h i (fun j => (x j : ℂ))‖) :
    curveBoxPole f pole := by
  obtain ⟨B,r,hB,hu⟩ := finite_generators K hk hcover δ hδ a f g h hh hg he
  exact ⟨B,r,hB,fun t ht he' => single_pole_balls hd ht pole hle (hu t t ht ht he').2.2⟩

end Q484.JointCrystal

