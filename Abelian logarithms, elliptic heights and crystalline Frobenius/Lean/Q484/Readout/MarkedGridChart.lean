import Q484.Readout.MarkedGridValues
import Q484.Readout.RowRadiusCost
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase

set_option maxHeartbeats 3200000 in
theorem markedGridChart {K L Ω : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) (c : E.parameters (Fin n)) (good : chartGood c)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (Q : fieldRows E.total L)
    (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (hi : Function.Injective label)
    (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (hQ : towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total Q) = exp ((N : ℂ)⁻¹ • u))
    (hl : ∀ v, towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total (label v)) =
      periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N v)
    (x : FullGrid (Fin n) N) {R W : ℝ} (hR : 0 < R) (hW : 2 ≤ W)
    {d m₀ : ℕ} {r M₁ : ℝ} (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M₁)
    (hrW : r ≤ 1 / (2 * M₁ * W ^ m₀))
    (idx : Option (Fin n) → Fin n ↪ Fin d)
    (z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ)
    (ht : ∀ x, chartKeep C Q label x → ∀ (ψ : L →+* ℂ) (v : Fin d → ℂ) j i w,
      (∀ l, ‖v l‖ = 1) →
      sectionTube C c good ψ (gridBlock Q label x j) (C.coord i)
        (fun l => (rowGridRadius C Q label x ψ r M₁ m₀ : ℂ) * v (idx j l)) w →
        z x ψ v (.inr (j,i)) = w) :
    let t := baseCoordinates ℂ c good
    let y := fun j w => exp (t.symm (gridLog e t u x j)) + exp (t.symm w)
    let τ := (conjugateEmbedding K L Ω 1).toRingHom
    (∀ j (w : Fin n → ℂ), ‖w‖ < R → (y j w).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U) →
    (∀ j i, ‖sectionAt C (C.coord i) (y j 0)‖ ≤ W) →
    chartKeep C Q label x ∧ rowHeight C Q label x τ ≤ W ∧
    ∀ v : Fin d → ℂ, (∀ l, ‖v l‖ = 1) → ∀ j i,
      z x τ v (.inr (j,i)) = sectionAt C (C.coord i)
        (y j (fun l => (r : ℂ) * v (idx j l))) := by
  intro t y τ hm hb
  obtain ⟨keep,hheight,tube⟩ := markedGridValues C c good e exp hexp ker u Q label
    hi ho hf hQ hl x hR hW hm hb
  refine ⟨keep,hheight,?_⟩
  intro v hv j i
  apply ht x keep τ v j i _ hv
  rw [rowGridRadius_eq_of_le C Q label x τ r M₁ m₀ hM hheight hrW]
  apply tube
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hr.le).mpr ?_) hrR
  intro l
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hv, mul_one, le_refl]

end Q484.Readout
