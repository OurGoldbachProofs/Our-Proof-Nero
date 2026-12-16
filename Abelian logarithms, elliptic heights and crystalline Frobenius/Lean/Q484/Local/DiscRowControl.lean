import Q484.Main.JetControl
import Q484.Main.ReceivingKeep

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase

variable {K F L : Type} [Field K] [Algebra K ℂ] [Field F] [CharZero F] [Algebra K F]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {C : RegularChart E.total base ρ} {H δ : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C H δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ) (σ : F →ₐ[K] L)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (x : FullGrid (Fin n) N)
    (rows : ∀ j, rowBound E C.U C.coord H (receivingPoints E σ (gridBlock Q label x j)))

include ctrl hD τ rows in
theorem discRowControl :
    ∃ hx : chartKeep C Q label x, ∀ j,
    ∃ hm : ∀ z : Fin n → L, ‖z‖ ≤ δ →
      (receivingPoints E σ (gridBlock Q label x j) + ep z).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U,
    ∀ t, let b := fun m => σ (sectionJet C D (gridBlock Q label x j) (hx j) (C.coord t) m);
         (∀ m, ‖b m‖ * δ ^ (∑ u, m u) ≤ H) ∧
         ∀ z : Fin n → L, ∀ hz : ‖z‖ ≤ δ,
           Summable (fun m => ‖b m * ∏ u, z u ^ m u‖) ∧
           sectionValue C.U (C.coord t) (receivingPoints E σ (gridBlock Q label x j) +
             ep z).toMul.left (hm z hz) = ∑' m, b m * ∏ u, z u ^ m u := by
  obtain ⟨hx,hb⟩ := grid_sections C σ Q label x rows
  exact ⟨hx,fun j => ctrl D hD τ _ (hx j) σ (hb j)⟩

include ctrl hD τ rows in
theorem discRowGauss (hx : chartKeep C Q label x) (j : Option (Fin n)) (t : ρ) (m : Fin n → ℕ) :
    ‖σ (sectionJet C D (gridBlock Q label x j) (hx j) (C.coord t) m)‖ *
      δ ^ (∑ u, m u) ≤ H := by
  obtain ⟨_,h⟩ := discRowControl ctrl hD τ σ Q label x rows
  exact ((h j).choose_spec t).1 m

end Q484.Local
