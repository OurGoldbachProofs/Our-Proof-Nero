import Q484.Readout.WeightedGrid
import Q484.Readout.RowSeriesCost
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.ChartFull
open Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Smooth Q484.Readout MvPolynomial

variable {K : Type} [Field K] {A : AbelianVariety K} {E : VectorExtension A}
    {ρ : Type} [Fintype ρ] {n : ℕ}

set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
theorem gridSeries [NumberField K]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) (hU : IsAffineOpen C.U)
    (c : E.parameters (Fin n)) (good : chartGood c)
    (gen : letI := (sectionConstants C).toAlgebra
           ∀ s : Γ(E.total.left,C.U), ∃ p : MvPolynomial ρ K, MvPolynomial.aeval C.coord p = s) :
    ∃ (a b m : ℕ) (M : ℝ), 0 < b ∧ 1 ≤ M ∧
    ∀ {L : Type} [Field L] [NumberField L] [Algebra K L] {N d : ℕ} [NeZero N]
      (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
      (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
      (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
      (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
      (r : FullGrid (Fin n) N → (L →+* ℂ) → ℝ)
      (_ : ∀ x ψ, 0 < r x ψ) (_ : ∀ x ψ, r x ψ ≤ 1)
      (_ : ∀ x ψ, r x ψ ≤ 1 / (2 * (M * rowHeight C Q label x ψ ^ m))),
    ∃ z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ,
      gridDirections (E := E) C c good Q label e r z ∧
      (∀ x ψ v, (∀ j, ‖v j‖ = 1) → ∀ l, ‖z x ψ v l‖ ≤ rowHeight C Q label x ψ * 2 ^ n) ∧
      (∀ x, chartKeep C Q label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) →
        z x ψ v (.inl ()) = (x.1.val : ℂ) / N + (r x ψ : ℂ) * v i) ∧
      (∀ x, chartKeep C Q label x → ∀ (ψ : L →+* ℂ) (v : Fin d → ℂ) j u w, (∀ l, ‖v l‖ = 1) →
        sectionTube C c good ψ (gridBlock Q label x j) (C.coord u)
          (fun l => (r x ψ : ℂ) * v (e j l)) w → z x ψ v (.inr (j,u)) = w) ∧
      ∃ coeff : FullGrid (Fin n) N → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) L → (Fin d → ℕ) → L,
        ∀ x P (ψ : L →+* ℂ) (v : Fin d → ℂ), (∀ k, ‖v k‖ = 1) →
          HasSum (fun h => ψ (coeff x P h) * (r x ψ : ℂ) ^ (∑ k, h k) * ∏ k, v k ^ h k)
            (eval (z x ψ v) (MvPolynomial.map ψ P)) := by
  obtain ⟨a,b,m,M,hb,hM,hgrid⟩ := weightedGridDirections C hU c good gen
  refine ⟨a,b,m,M,hb,hM,?_⟩
  intro L _ _ _ N d _ Q label hi ho hf i e r hr hr' hrad
  obtain ⟨z,hdir,hz,h0,ht,_,hint⟩ := hgrid Q label hi ho hf i e r hr hr' hrad
  refine ⟨z,hdir,hz,h0,ht,?_⟩
  have clear (s : L) : IdealClears (⊥ : Ideal (𝓞 L)) s := by
    intro l hl
    have he : l = 0 := hl
    exact ⟨0, by simp [he]⟩
  have hheight (x : FullGrid (Fin n) N) (ψ : L →+* ℂ) : 1 ≤ rowHeight C Q label x ψ * 2 ^ n :=
    one_le_mul_of_one_le_of_one_le (by linarith [two_le_rowHeight C Q label x ψ])
      (one_le_pow₀ (by norm_num))
  have hs := hint (fun _ => ⊥) 0 (fun _ _ => clear _) (fun _ _ _ _ => clear _)
  obtain ⟨G,hG,_⟩ := rowSeriesCost (fun _ => ⊥)
    (fun _ => (⊥ : Ideal (𝓞 L)) ^ a * Ideal.span {(b : 𝓞 L)}) 0 r
    (fun x ψ => rowHeight C Q label x ψ * 2 ^ n) z hs hheight hr hr' hz
  exact ⟨fun x P k => ∑ j ∈ P.support, P.coeff j * G x j k, hG⟩

end Q484.ChartFull
