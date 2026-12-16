import Q484.Readout.ChartKeep

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n N d : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}

set_option maxHeartbeats 2000000 in
theorem rowGalois (C : RegularChart E.total base ρ)
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (τ : L →+* ℂ) (g : L ≃ₐ[K] L)
    (rad : FullGrid (Fin n) N → (L →+* ℂ) → ℝ)
    (chart : FullGrid (Fin n) N → (L →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ)
    (e : Option (Fin n) → Fin n ↪ Fin d)
    (f : Fin N → ℝ → (Fin d → ℂ) → ℂ)
    (hr : ∀ x, rad x (τ.comp g.toRingEquiv.toRingHom) =
      rad (fullGridPerm label hi ho Q hf g x) τ)
    (hoff : ∀ x, ¬ chartKeep C Q label x → ∀ ψ v, (∀ i, ‖v i‖ = 1) → chart x ψ v = 0)
    (h0 : ∀ x, chartKeep C Q label x → ∀ ψ v, (∀ i, ‖v i‖ = 1) →
      chart x ψ v (.inl ()) = f x.1 (rad x ψ) v)
    (hs : ∀ x (hx : chartKeep C Q label x) (ψ : L →+* ℂ) (v : Fin d → ℂ) j u, (∀ i, ‖v i‖ = 1) →
      HasSum (fun k => ψ (sectionJet C D (gridBlock Q label x j) (hx j) (C.coord u) k) *
        ∏ l, ((rad x ψ : ℂ) * v (e j l)) ^ k l) (chart x ψ v (.inr (j,u)))) :
    ∀ x v, (∀ i, ‖v i‖ = 1) → chart x (τ.comp g.toRingEquiv.toRingHom) v =
      chart (fullGridPerm label hi ho Q hf g x) τ v := by
  intro x v hv
  let y := fullGridPerm label hi ho Q hf g x
  have hy : chartKeep C Q label y ↔ chartKeep C Q label x :=
    chartKeep_fullGridPerm C Q label hi ho hf g x
  by_cases hx : chartKeep C Q label x
  · funext a
    rcases a with (_ | ⟨j,u⟩)
    · rw [h0 x hx _ v hv, h0 y (hy.mpr hx) _ v hv, hr]
      rfl
    · have he (k : Fin n → ℕ) :
          (τ.comp g.toRingEquiv.toRingHom) (sectionJet C D (gridBlock Q label x j)
            (hx j) (C.coord u) k) =
          τ (sectionJet C D (gridBlock Q label y j) (hy.mpr hx j) (C.coord u) k) :=
        congrArg τ (sectionJet_galois C D g _ _ (gridBlock_smul Q label hi ho hf g x j)
          (hx j) (hy.mpr hx j) (C.coord u) k)
      have h := hs x hx (τ.comp g.toRingEquiv.toRingHom) v j u hv
      simp only [he, hr] at h
      exact h.unique (hs y (hy.mpr hx) τ v j u hv)
  · exact (hoff x hx _ v hv).trans (hoff y (mt hy.mp hx) τ v hv).symm

end Q484.Readout

