import Q484.Main.PolynomialRow
import Q484.Local.WeightedLetterIdentity

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Signed
open Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Smooth
open Q484.Local Q484.Main MvPolynomial Q484.PositiveSection
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange Q484.Scales
attribute [local instance] sectionAlgebra

private theorem cm_mark_row_unique {F : Type} [Field F] {l : ℕ} (ψ : F →+* ℂ)
    (r : ℝ) (hr : 0 < r) (a b : (Fin l → ℕ) → F)
    (h : ∀ v : Fin l → ℂ, (∀ j, ‖v j‖ = 1) →
      HasSum (fun t => (ψ (a t) - ψ (b t)) * (r : ℂ) ^ (∑ j, t j) * ∏ j, v j ^ t j)
        (0 : ℂ)) : a = b := by
  funext k
  let c := fun t : Fin l → ℕ => (ψ (a t) - ψ (b t)) * (r : ℂ) ^ (∑ j, t j)
  have hc : Summable (fun t => ‖c t‖) := by
    simpa [c] using (h (fun _ => 1) (by simp)).summable.norm
  have hb := polycircle_series_coeff_le c k (fun _ => 0) hc h
    (show ∀ v : Fin l → ℂ, (∀ j, ‖v j‖ = 1) → ‖(0 : ℂ)‖ ≤ 0 from by simp)
  have hz : c k = 0 := norm_le_zero_iff.mp hb
  have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  exact ψ.injective (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hn)))

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 4096 in
theorem cm_mark_row {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field L] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {ρ : Type} [Fintype ρ] {x₀ : fieldSource K ⟶ E.total}
    (C : RegularChart E.total x₀ ρ) (params : E.parameters (Fin n)) (good : chartGood params)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    {l : ℕ} (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    {S : Finset (Fin l → ℕ)} {Y : Type} (idx : Y ≃ FullGrid (Fin n) N × ↥S)
    (M D₀ d : ℕ) (Q₀ : ℝ) (im : K) (r₀ : ℝ) (raw : Matrix Y Y L) (ψ : L →+* ℂ)
    (hrow : polynomialRow C params good Q label i e idx M D₀ d Q₀ im r₀ raw) :
    letI := (sectionConstants C).toAlgebra
    let D := ((n+1) * (D₀ + d + 2) + 2) * (M + 1)
    let B := Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M)
    ∃ (bits : ℕ) (rad : FullGrid (Fin n) N → (L →+* ℂ) → ℝ), (∀ x ψ, 0 < rad x ψ) ∧
    ∃ z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin l → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ,
      gridDirections (E := E) C params good Q label e rad z ∧
      (∀ x ψ v, (∀ j, ‖v j‖ = 1) → ∀ l, ‖z x ψ v l‖ ≤ rowHeight C Q label x ψ * 2 ^ n) ∧
      (∀ x, chartKeep C Q label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) →
        z x ψ v (.inl ()) = (x.1.val : ℂ) / N + (rad x ψ : ℂ) * v i) ∧
      (∀ x, chartKeep C Q label x → ∀ (ψ : L →+* ℂ) (v : Fin l → ℂ) j u w, (∀ l, ‖v l‖ = 1) →
        sectionTube C params good ψ (gridBlock Q label x j) (C.coord u)
          (fun l => (rad x ψ : ℂ) * v (e j l)) w → z x ψ v (.inr (j,u)) = w) ∧
      ∃ δ : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U),
        SectionDirectionsL (E := E) C params good (fun j => δ j) ∧
        ∃ q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) L,
          let a := fun x => letterCoeff q (letterCoordinates C Q label i e (fun j => δ j) x)
          raw = shiftedJet S idx 1 a ∧ q.totalDegree ≤ D ∧
          (∀ (τ : L →+* ℂ) j, ‖τ (q.coeff j)‖ ≤ B * Real.exp r₀ + 2 / (2 : ℝ)^bits) ∧
          (∀ j, ∃ m k : ℤ, (2 : L)^bits * q.coeff j =
            (m : L) + (k : L) * algebraMap K L im) ∧
          ∀ x (τ : L →+* ℂ) (v : Fin l → ℂ), (∀ j, ‖v j‖ = 1) →
            HasSum (fun k => τ (a x k) * (rad x τ : ℂ) ^ (∑ j, k j) * ∏ j, v j ^ k j)
              (eval (z x τ v) (MvPolynomial.map τ q)) := by
  letI := (sectionConstants C).toAlgebra
  intro D B
  obtain ⟨bits,r,hr,z,dir,bound,h0,tube,a,q,hu,hd,hb,hden,ha⟩ := hrow
  refine ⟨bits,r,hr,z,dir,bound,h0,tube,?_⟩
  obtain ⟨δ,hδ,hzero,hs⟩ := dir
  refine ⟨δ,hδ,q,?_⟩
  let actual := fun x => letterCoeff q (letterCoordinates C Q label i e (fun j => δ j) x)
  have he : a = actual := by
    funext x
    apply cm_mark_row_unique ψ (r x ψ) (hr x ψ)
    intro v hv
    have hactual : HasSum (fun k => ψ (actual x k) * (r x ψ : ℂ) ^ (∑ j, k j) *
        ∏ j, v j ^ k j) (eval (z x ψ v) (MvPolynomial.map ψ q)) := by
      let w := fun j => (r x ψ : ℂ) * v j
      have hh (u : Unit ⊕ (Option (Fin n) × ρ)) :
          HasSum (fun k => ψ (letterCoordinates C Q label i e (fun l => δ l) x u k) *
            ∏ j, w j ^ k j) (z x ψ v u) := by
        by_cases hx : chartKeep C Q label x
        · rw [letterCoordinates, dif_pos hx]
          rcases u with ⟨⟩ | ⟨j,t⟩
          · rw [h0 x hx ψ v hv]
            simpa only [Sum.elim_inl, map_div₀, map_natCast, w] using
              affineJet_hasSum ((x.1.val : L) / N) i ψ w
          · exact inflateJet_hasSum ψ (e j) _ w (hs x hx ψ v j t hv)
        · simp only [letterCoordinates, dif_neg hx, Pi.zero_apply, map_zero, zero_mul, hzero x hx ψ v hv]
          exact hasSum_zero
      simpa only [w, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc] using
        letterCoeff_sum ψ q _ w (z x ψ v) hh
    simpa only [sub_mul, sub_self, Pi.sub_apply] using (ha x ψ v hv).sub hactual
  rw [he] at hu ha
  exact ⟨hu,hd,hb,hden,ha⟩

end Q484.Signed
