import Q484.Readout.ActualLevel
import Q484.Main.ArithmeticSelection

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
open Q484.Geometry Q484.Readout Q484.Quant Matrix Q484.Upper

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ] [ac : IsAlgClosure K Ω]
    {A : AbelianVariety K} {I V : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V]

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

include ac in
theorem selected_grid_action (E : VectorExtension A) (R : E.points)
    (L : ℕ → IntermediateField K Ω) [∀ r, FiniteDimensional K (L r)]
    (N : ℕ → ℕ) (hN : ∀ᶠ r in atTop, 0 < N r)
    (hroot : ∀ᶠ r in atTop, ∀ z : Ω, z ^ N r = 1 → z ∈ L r)
    (e : (I → ℂ) ≃ₗ[ℂ] V) (exp : V →+ fieldRows E.total ℂ)
    (ker : ∀ z : I → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : V ≃ₗ[ℂ] (I → ℂ)) (u : V)
    (Q : ∀ r, fieldRows E.total (L r))
    (label : ∀ r, (I → ZMod (N r)) →+ fieldRows E.total (L r))
    (hQ : ∀ᶠ r in atTop, towerPoints K Ω ℂ E.total (towerPoints K (L r) Ω E.total (Q r)) =
      exp ((N r : ℂ)⁻¹ • u))
    (hl : ∀ᶠ r in atTop, ∀ v, towerPoints K Ω ℂ E.total (towerPoints K (L r) Ω E.total (label r v)) =
      periodValue (exp.comp e.toLinearMap.toAddMonoidHom) (N r) v)
    (data : ∀ᶠ r in atTop,
        N r • towerPoints K (L r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) R ∧
        Function.Injective (label r) ∧
        ∀ y : fieldRows E.total (L r), N r • y = 0 → ∃ x, label r x = y)
    (k : ℕ) :
    ∀ᶠ r in atTop,
    letI : NumberField (L r) := towerNumberField K (L r)
    ∃ (_nz : NeZero (N r)) (hi : Function.Injective (label r))
      (ho : ∀ y : fieldRows E.total (L r), N r • y = 0 → ∃ v, label r v = y)
      (hf : ∀ g : L r ≃ₐ[K] L r, g • (N r • Q r) = N r • Q r),
    letI : NeZero (N r) := _nz
    ∃ ζ : (L r), IsPrimitiveRoot ζ (N r) ∧
      towerEmbedding (L r) ζ = Complex.exp (2 * Real.pi * Complex.I / (N r)) ∧
    ∀ g : (L r) ≃ₐ[K] (L r), ∃ κ : (ZMod (N r))ˣ, g ζ = ζ ^ (κ : ZMod (N r)).val ∧
    (∀ (f : Fin k → (Letter I → ZMod (N r)) →ₗ[ZMod (N r)] ZMod (N r))
        (v : (Fin k → Letter I) → ZMod (N r)),
      let a := frequencyPair (fun j₀ => frequencyAction (globalLetter (label r) hi ho (Q r) hf) κ g (f j₀))
        ((κ ^ (1 - (k : ℤ))) • (globalOrdered (label r) hi ho (Q r) hf k g v))
      orbitEmbedding (towerEmbedding (L r)) g (ζ ^ (frequencyPair f v).val) =
        Complex.exp (2 * Real.pi * Complex.I * a.val / (N r))) ∧
    ∀ p : Fin k → FullGrid I (N r),
    let q := orderedGridPerm (label r) hi ho (Q r) hf k g p
    let P := gridPointEquiv (Q r) (label r) hi ho
    let σ := embeddingArrow (conjugateEmbedding K (L r) Ω g)
    (∀ j₀, (q j₀).1 = (p j₀).1) ∧
    (∀ j₀, g • (P (p j₀)).val.2.1 = (P (q j₀)).val.2.1) ∧
    (∀ j₀ j, g • (P (p j₀)).val.2.2 j = (P (q j₀)).val.2.2 j) ∧
    globalOrdered (label r) hi ho (Q r) hf k g
      (fun z => ∏ j₀, globalRow (p j₀).1.val (p j₀).2.1 (p j₀).2.2 (z j₀)) =
      (fun z => ∏ j₀, globalRow (q j₀).1.val (q j₀).2.1 (q j₀).2.2 (z j₀)) ∧
    (∀ j₀, restrictPoints E.total σ (P (p j₀)).val.2.1 =
      exp (t.symm (((N r) : ℂ)⁻¹ • (((q j₀).1.val : ℂ) • t u + periodMatrix e t *ᵥ
        (fun i => (((q j₀).2.1 i).val : ℂ)))))) ∧
    ∀ j₀ j, restrictPoints E.total σ ((P (p j₀)).val.2.2 j) =
      exp (t.symm (((N r) : ℂ)⁻¹ • (periodMatrix e t *ᵥ (fun i => (((q j₀).2.2 j i).val : ℂ))))) := by
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  filter_upwards [hN,hroot,hQ,hl,data] with r hr hζ hq hp hdata
  letI : NumberField (L r) := towerNumberField K (L r)
  letI nz : NeZero (N r) := ⟨hr.ne'⟩
  obtain ⟨hd,hi,ho⟩ := hdata
  have hf := divisionFixed E (N r) R (Q r) hd
  exact ⟨nz,hi,ho,hf,actual_level_grid E (L r) hζ e exp ker t u (Q r) (label r) hi ho hf hq hp k⟩

end Q484.Main
