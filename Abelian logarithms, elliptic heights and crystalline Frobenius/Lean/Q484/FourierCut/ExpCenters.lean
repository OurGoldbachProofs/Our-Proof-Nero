import Q484.FourierCut.AffineCover
import Q484.FourierCut.AffineAnalytic

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.FourierCut
open Q484.Geometry Q484.Readout Q484.Arch Q484.TangentBase Metric
set_option maxHeartbeats 3200000

private theorem affine_cover_centers {d p : ℕ} {σ : Type} [Fintype σ]
    (K : Fin p → Set (Fin d → ℂ)) (hk : ∀ i, IsCompact (K i))
    (δ : Fin p → ℝ) (hδ : ∀ i, 0 < δ i)
    (X : Fin p → Scheme) [∀ i, IsAffine (X i)]
    (h : ∀ i, Γ(X i, ⊤)) (t : ∀ i, σ → Γ((X i).basicOpen (h i), ⊤))
    (ev : ∀ i, (Fin d → ℂ) → Γ(X i, ⊤) →+* ℂ)
    (ha : ∀ i, ∀ s : Γ(X i, ⊤),
      AnalyticOnNhd ℂ (fun y => ev i y s) (cthickening (δ i) (K i)))
    (f : (Fin d → ℂ) → σ → ℂ)
    (he : ∀ i, ∀ y ∈ cthickening (δ i) (K i), ev i y (h i) ≠ 0 →
      ∃ v : Γ((X i).basicOpen (h i), ⊤) →+* ℂ,
        (∀ s, v (((X i).basicOpen (h i)).ι.appTop s) = ev i y s) ∧
          ∀ j, f y j = v (t i j)) :
    ∃ (B : ℝ) (R : ℕ), 1 ≤ B ∧ ∀ margin : ℝ, 0 < margin → margin ≤ 1 →
      ∀ i, ∀ y ∈ K i, margin ≤ ‖ev i y (h i)‖ →
        ∀ l, ‖f y l‖ ≤ B * (margin ^ R)⁻¹ := by
  choose a g hg hf using fun i => affinePoleOn (h i) (t i) (ev i) (ha i) f (he i)
  choose B hb hu using fun i => poleBall (hk i) (hδ i) (a i) f (g i)
    (fun y => ev i y (h i)) (ha i (h i)) (hg i) (hf i)
  obtain ⟨C, hc⟩ := (Set.finite_range B).bddAbove
  obtain ⟨A, ha'⟩ := (Set.finite_range a).bddAbove
  have hc' : 1 ≤ max 1 C := le_max_left _ _
  refine ⟨max 1 C, A, hc', ?_⟩
  intro eta hp heta i y hy hm l
  have hb' : 0 < B i := zero_lt_one.trans_le (hb i)
  have hbc : B i ≤ max 1 C := (hc (Set.mem_range_self i)).trans (le_max_right _ _)
  refine ((hu i eta hp heta y hy hm).2 y (mem_closedBall_self (by positivity)) l).trans ?_
  apply mul_le_mul hbc _ (by positivity) (zero_le_one.trans hc')
  rw [← one_div, ← one_div (eta ^ A)]
  exact one_div_le_one_div_of_le (by positivity : 0 < eta ^ A)
    (pow_le_pow_of_le_one hp.le heta (ha' (Set.mem_range_self i)))

theorem exists_exponential_cover_centers
    {F : Type} [Field F] [Algebra F ℂ] {A : AbelianVariety F}
    {E : VectorExtension A} {n d p : ℕ} {σ : Type} [Fintype σ]
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hx : complexExponential E exp)
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (b : fieldRows E.total ℂ) (M : (Fin d → ℂ) →L[ℂ] (Fin n → ℂ))
    (K : Fin p → Set (Fin d → ℂ)) (hk : ∀ i, IsCompact (K i))
    (δ : Fin p → ℝ) (hδ : ∀ i, 0 < δ i)
    (T : Fin p → Over (Spec (.of F))) [∀ i, IsAffine (T i).left]
    (j : ∀ i, T i ⟶ E.total) [∀ i, IsOpenImmersion (j i).left]
    (hm : ∀ i, ∀ y ∈ cthickening (δ i) (K i),
      (b + exp (u.symm (M y))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ (j i).left ''ᵁ ⊤)
    (h : ∀ i, Γ((T i).left, ⊤)) (t : ∀ i, σ → Γ((T i).left.basicOpen (h i), ⊤))
    (f : (Fin d → ℂ) → σ → ℂ)
    (hs : ∀ i, (cthickening (δ i) (K i)).Nonempty)
    (he : ∀ i, ∀ y ∈ cthickening (δ i) (K i),
      ∀ w : Over.mk (fieldSpecMap F ℂ) ⟶ T i, w ≫ j i = (b + exp (u.symm (M y))).toMul →
      affineExpEval (T i) (fun _ : Fin d → ℂ => w) y (h i) ≠ 0 →
      ∀ l, f y l = affineBasicEval (h i) (t i)
        (affineExpEval (T i) (fun _ : Fin d → ℂ => w)) y l) :
    ∃ lift : ∀ i, (Fin d → ℂ) → (Over.mk (fieldSpecMap F ℂ) ⟶ T i),
      (∀ i y, (b + exp (u.symm (M y))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈
        (j i).left ''ᵁ ⊤ → lift i y ≫ j i = (b + exp (u.symm (M y))).toMul) ∧
    ∃ (B : ℝ) (R : ℕ), 1 ≤ B ∧ ∀ margin : ℝ, 0 < margin → margin ≤ 1 →
      ∀ i, ∀ y ∈ K i, margin ≤ ‖affineExpEval (T i) (lift i) y (h i)‖ →
        ∀ l, ‖f y l‖ ≤ B * (margin ^ R)⁻¹ := by
  choose lift hp _ using fun i => exists_affineExpEval hx u b M (j i) (hs i) (hm i)
  refine ⟨lift, hp, ?_⟩
  refine affine_cover_centers K hk δ hδ (fun i => (T i).left) h t
    (fun i => affineExpEval (T i) (lift i))
    (fun i => affineExpEval_analytic hx u b M (j i) (lift i) (hm i) (hp i)) f ?_
  intro i y hy hn
  have hu := isUnit_iff_ne_zero.mpr hn
  refine ⟨IsLocalization.Away.lift (h i) hu, fun s => ?_, fun l => ?_⟩
  · exact IsLocalization.Away.lift_eq (S := Γ((T i).left.basicOpen (h i), ⊤)) (h i) hu s
  · have heval : f y l = affineBasicEval (h i) (t i) (affineExpEval (T i) (lift i)) y l :=
      he i y hy (lift i y) (hp i y (hm i y hy)) hn l
    rw [heval]
    simp only [affineBasicEval, dite_eq_left hn]

end Q484.FourierCut
