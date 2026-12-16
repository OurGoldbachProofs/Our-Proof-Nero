import Q484.Readout.WeightedSection
import Q484.Readout.RowHeightEquiv
import Q484.Readout.RowChartChoice
import Q484.Readout.IntegralGridRows
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Smooth

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}

set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

def gridDirections {N d : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) (c : E.parameters (Fin n)) (good : chartGood c)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (e : Option (Fin n) → Fin n ↪ Fin d)
    (r : FullGrid (Fin n) N → (L →+* ℂ) → ℝ)
    (z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ) : Prop :=
  letI := (sectionConstants C).toAlgebra
  ∃ D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U),
    SectionDirectionsL (E := E) C c good (fun i => D i) ∧
    (∀ x, ¬chartKeep C Q label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) → z x ψ v = 0) ∧
    ∀ x (hx : chartKeep C Q label x) (ψ : L →+* ℂ) (v : Fin d → ℂ) j u, (∀ i, ‖v i‖ = 1) →
      HasSum (fun k => ψ (sectionJet C (fun i => D i) (gridBlock Q label x j) (hx j) (C.coord u) k) *
        ∏ l, ((r x ψ : ℂ) * v (e j l)) ^ k l) (z x ψ v (.inr (j,u)))

theorem weightedGridDirections [NumberField K]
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
      (∀ (τ : L →+* ℂ) (g : L ≃ₐ[K] L),
        (∀ x, r x (τ.comp g.toRingEquiv.toRingHom) = r (fullGridPerm label hi ho Q hf g x) τ) →
        ∀ x v, (∀ l, ‖v l‖ = 1) → z x (τ.comp g.toRingEquiv.toRingHom) v =
          z (fullGridPerm label hi ho Q hf g x) τ v) ∧
      ∀ (I : FullGrid (Fin n) N → Ideal (𝓞 L)) (J : ℕ),
      (∀ x, chartKeep C Q label x → IdealClears (I x) ((x.1.val : L) / N)) →
      (∀ x (hx : chartKeep C Q label x) j u, IdealClears (I x)
        (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hx j))) →
      ∀ x u, IntegralSeries (fun t : RowTests L d => t.1)
        (fun t l => (r x t.1 : ℂ) * t.2.val l) (I x) ((I x) ^ a * Ideal.span {(b : 𝓞 L)}) J 1
        (fun t => z x t.1 t.2.val u) := by
  obtain ⟨a,b,m,M,D,hb,hM,hdir,⟨D₀,rfl⟩,hflow,htube,H⟩ := weightedSection C hU c good gen
  refine ⟨a,b,m,M,hb,hM,?_⟩
  intro L _ _ _ N d _ Q label hi ho hf i e r hr h1 hrad
  have hW (x : FullGrid (Fin n) N) (ψ : L →+* ℂ) : 2 ≤ rowHeight C Q label x ψ * 2 ^ n :=
    (two_le_rowHeight C Q label x ψ).trans
      (le_mul_of_one_le_right (by linarith [two_le_rowHeight C Q label x ψ]) (one_le_pow₀ (by norm_num)))
  obtain ⟨z,hzero,h0,hs,hbound⟩ := rowChartChoice C (fun i => D₀ i) Q label i e (fun x ψ => (hr x ψ).le) h1 hW
    (fun x hx ψ j u w hw => hflow _ (hx j) ψ
      (by linarith [two_le_rowHeight C Q label x ψ] : 1 ≤ rowHeight C Q label x ψ)
      (rowHeight_bound C Q label x ψ hx j) u w (hw.trans (hrad x ψ)))
  refine ⟨z,⟨D₀,hdir,hzero,hs⟩,hbound,h0,?_,?_,?_⟩
  · intro x hx ψ v j u w hv ht
    exact (hs x hx ψ v j u hv).unique (htube _ (hx j) ψ u _ w ht)
  · intro τ g he
    exact rowGalois C (fun i => D₀ i) Q label hi ho hf τ g r z e
      (fun j t v => (j.val : ℂ) / N + (t : ℂ) * v i) he hzero h0 hs
  · intro I J hx hy x u
    by_cases h : chartKeep C Q label x
    · refine H (fun t : RowTests L d => t.1) (fun t l => (r x t.1 : ℂ) * t.2.val l)
        (I x) J i e _ (hx x h) (gridBlock Q label x) h (fun t => z x t.1 t.2.val)
        ?_ ?_ (hy x h) u
      · intro t
        simpa only [map_div₀, map_natCast] using h0 x h t.1 t.2.val t.2.property
      · exact fun t j l => hs x h t.1 t.2.val j l t.2.property
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · intro k _ l _
        exact ⟨0, by simp⟩
      · intro t
        simp only [hzero x h t.1 t.2.val t.2.property, Pi.zero_apply, map_zero, zero_mul]
        exact hasSum_zero

theorem weightedGrid [NumberField K]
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
      (∀ x ψ v, (∀ j, ‖v j‖ = 1) → ∀ l, ‖z x ψ v l‖ ≤ rowHeight C Q label x ψ * 2 ^ n) ∧
      (∀ x, chartKeep C Q label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) →
        z x ψ v (.inl ()) = (x.1.val : ℂ) / N + (r x ψ : ℂ) * v i) ∧
      (∀ x, chartKeep C Q label x → ∀ (ψ : L →+* ℂ) (v : Fin d → ℂ) j u w, (∀ l, ‖v l‖ = 1) →
        sectionTube C c good ψ (gridBlock Q label x j) (C.coord u)
          (fun l => (r x ψ : ℂ) * v (e j l)) w → z x ψ v (.inr (j,u)) = w) ∧
      (∀ (τ : L →+* ℂ) (g : L ≃ₐ[K] L),
        (∀ x, r x (τ.comp g.toRingEquiv.toRingHom) = r (fullGridPerm label hi ho Q hf g x) τ) →
        ∀ x v, (∀ l, ‖v l‖ = 1) → z x (τ.comp g.toRingEquiv.toRingHom) v =
          z (fullGridPerm label hi ho Q hf g x) τ v) ∧
      ∀ (I : FullGrid (Fin n) N → Ideal (𝓞 L)) (J : ℕ),
      (∀ x, chartKeep C Q label x → IdealClears (I x) ((x.1.val : L) / N)) →
      (∀ x (hx : chartKeep C Q label x) j u, IdealClears (I x)
        (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hx j))) →
      ∀ x u, IntegralSeries (fun t : RowTests L d => t.1)
        (fun t l => (r x t.1 : ℂ) * t.2.val l) (I x) ((I x) ^ a * Ideal.span {(b : 𝓞 L)}) J 1
        (fun t => z x t.1 t.2.val u) := by
  obtain ⟨a,b,m,M,hb,hM,H⟩ := weightedGridDirections C hU c good gen
  refine ⟨a,b,m,M,hb,hM,?_⟩
  intro L _ _ _ N d _ Q label hi ho hf i e r hr h1 hrad
  obtain ⟨z,_,hz⟩ := H Q label hi ho hf i e r hr h1 hrad
  exact ⟨z,hz⟩

end Q484.Readout

