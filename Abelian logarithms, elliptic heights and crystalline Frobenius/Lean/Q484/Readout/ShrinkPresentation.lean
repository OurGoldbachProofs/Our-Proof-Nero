import Q484.Readout.TransferCircle
import Q484.Readout.DirectionTube
import Q484.Readout.WeightedGrid

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase MvPolynomial

set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

theorem shrinkPresentation {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n N d : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) (c : E.parameters (Fin n)) (good : chartGood c)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
    (rad : FullGrid (Fin n) N → (L →+* ℂ) → ℝ)
    (z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ)
    (hd : gridDirections (E := E) C c good Q label e rad z)
    (x : FullGrid (Fin n) N) (hx : chartKeep C Q label x) (ψ : L →+* ℂ)
    (hr : 0 < rad x ψ)
    (h0 : ∀ w, (∀ j, ‖w j‖ = 1) → z x ψ w (.inl ()) =
      (x.1.val : ℂ) / N + (rad x ψ : ℂ) * w i)
    (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) L)
    (a : (Fin d → ℕ) → L)
    (ha : ∀ w, (∀ j, ‖w j‖ = 1) →
      HasSum (fun k => ψ (a k) * (rad x ψ : ℂ) ^ (∑ j, k j) * ∏ j, w j ^ k j)
        (eval (z x ψ w) (MvPolynomial.map ψ q)))
    (s : ℝ) (v : Fin d → ℂ) (y : Unit ⊕ (Option (Fin n) × ρ) → ℂ)
    (hy : y (.inl ()) = (x.1.val : ℂ) / N + (s : ℂ) * v i)
    (ht : ∀ j u, sectionTube C c good ψ (gridBlock Q label x j) (C.coord u)
      (fun l => (s : ℂ) * v (e j l)) (y (.inr (j,u)))) :
    HasSum (fun k => ψ (a k) * (s : ℂ) ^ (∑ j, k j) * ∏ j, v j ^ k j)
      (eval y (MvPolynomial.map ψ q)) := by
  letI := (sectionConstants C).toAlgebra
  obtain ⟨D,hD,_,hseries⟩ := hd
  refine transferCircle ψ i e ((x.1.val : L) / N)
    (fun j u => sectionJet C (fun i => D i) (gridBlock Q label x j) (hx j) (C.coord u))
    q a (rad x ψ) hr (z x ψ) ?_ (fun w hw j u => hseries x hx ψ w j u hw)
    ha s v y ?_ ?_
  · simpa only [map_div₀, map_natCast] using h0
  · simpa only [map_div₀, map_natCast] using hy
  · intro j u
    exact sectionJet_tube C c good (fun i => D i) hD ψ (gridBlock Q label x j) (hx j)
      (C.coord u) _ _ (ht j u)

end Q484.Readout
