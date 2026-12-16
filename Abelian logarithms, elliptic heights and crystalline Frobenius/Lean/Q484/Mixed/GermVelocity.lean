import Q484.Mixed.DirectionTranslate
import Q484.Mixed.DirectionAxis
import Q484.AddGauss.AxisUnique

open AlgebraicGeometry CategoryTheory Q484.Geometry Q484.Local Q484.TangentBase
open Q484.AddGauss Filter Topology
open scoped CategoryTheory.MonObj

namespace Q484.Mixed
attribute [local instance] chartAlgebra pointAnalyticTopology fieldPointTopology VectorExtension.ambientTopology

set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

open scoped Classical in
theorem direction_germ (p : ℕ) [Fact p.Prime]
    {K : Type} [Field K] (L : Type) [NontriviallyNormedField L] [CompleteSpace L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (e : (Fin n → L) → E.ambientPoints L) (he : ContinuousAt e 0) (he0 : e 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2)
    (hd : HasFDerivAt (E.ambientCoord c ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0)
    (han : AnalyticAt L (E.ambientCoord c ∘ e) 0)
    (i : Fin n) {σ : Type*} [Fintype σ]
    (D : RegularChart (ambientBase E.total L) (baseOrigin L E.origin) σ)
    (f : Γ((ambientBase E.total L).left, D.U)) :
    (∀ᶠ t in 𝓝 (0 : L), pointSupport _
      (ambientAddEquiv E.total L (e (Pi.single i t))).toMul ∈ D.U) ∧
    HasDerivAt (fun t => if h : pointSupport _
        (ambientAddEquiv E.total L (e (Pi.single i t))).toMul ∈ D.U then
      chartEvaluation D (ambientAddEquiv E.total L (e (Pi.single i t))).toMul h f else 0)
      (Lie.eval _ _ (baseTangentBasis L c hc i)
        ((ambientBase E.total L).left.presheaf.germ D.U _ D.he f)) 0 := by
  letI := ambientBaseFinite E.total L
  let C := Q484.TangentBase.baseChart L c
  obtain ⟨idx, hidx, V, hV, hv, hp, gen⟩ :=
    affine_overlap C D (𝟙 _) _ C.he (by simpa using D.he)
  have hsub : V.U ≤ D.U := by simpa using hp
  obtain ⟨b, hb, hm, hvel⟩ := direction_axis p L E c hc e he he0 ha hd han i V hV hv gen
  have hg : (ambientBase E.total L).left.presheaf.germ V.U _ V.he
      (chartRestriction V D (𝟙 _) hp f) =
      (ambientBase E.total L).left.presheaf.germ D.U _ D.he f := by
    change (ambientBase E.total L).left.presheaf.germ V.U _ V.he
      (Scheme.Hom.appLE (𝟙 (ambientBase E.total L).left) D.U V.U hp f) = _
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp]
    exact (ambientBase E.total L).left.presheaf.germ_res_apply (homOfLE hsub) _ V.he f
  constructor
  · filter_upwards [hb] with t ht
    rw [← ht]
    exact hsub (hm t)
  rw [← hg]
  apply (hvel _).congr_of_eventuallyEq
  filter_upwards [hb] with t ht
  rw [← ht, dif_pos (hsub (hm t))]
  have h := DFunLike.congr_fun (chartEvaluation_restrict V D (𝟙 _) hp (b t).toMul (hm t)) f
  simpa using h.symm



open Q484.Spread Q484.Readout
open scoped Classical in
theorem direction_section (p : ℕ) [Fact p.Prime]
    {K : Type} [Field K] (L : Type) [NontriviallyNormedField L] [CompleteSpace L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (e : (Fin n → L) → E.ambientPoints L) (he : ContinuousAt e 0) (he0 : e 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2)
    (hd : HasFDerivAt (E.ambientCoord c ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0)
    (han : AnalyticAt L (E.ambientCoord c ∘ e) 0)
    {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) :
    letI := (sectionConstants C).toAlgebra
    ∀ D : Fin n → Derivation K Γ(E.total.left, C.U) Γ(E.total.left, C.U),
    (∀ (M : Type) [NontriviallyNormedField M] [Algebra K M] (y : fieldRows E.total M)
      (hy : y.toMul.left (⊥ : PrimeSpectrum M) ∈ C.U) (s : Γ(E.total.left,C.U)) (i : Fin n),
      Lie.eval _ _ (baseTangentBasis M c hc i)
        ((translatedSectionChartL C y hy s).germ ()) =
      sectionValue C.U (D i s) y.toMul.left hy) →
    let val := fun (y : fieldRows E.total L) (s : Γ(E.total.left,C.U)) =>
      if h : y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U then
        sectionValue C.U s y.toMul.left h else 0
    ∀ i : Fin n, ∀ y : fieldRows E.total L, y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U →
      ∀ s : Γ(E.total.left,C.U),
        HasDerivAt (fun t => val (y + e (Pi.single i t)) s) (val y (D i s)) 0 := by
  letI := (sectionConstants C).toAlgebra
  intro D hD val i y hy s
  let B := translatedSectionChartL C y hy s
  obtain ⟨hm,hvel⟩ := direction_germ p L E c hc e he he0 ha hd han i B (B.coord ())
  have hv : val y (D i s) =
      Lie.eval _ _ (baseTangentBasis L c hc i) (B.germ ()) := by
    unfold val
    rw [dif_pos hy]
    exact (hD L y hy s i).symm
  rw [hv]
  apply hvel.congr_of_eventuallyEq
  filter_upwards [hm] with t ht
  obtain ⟨hz,hz'⟩ := translatedSection_evalL C y hy s (e (Pi.single i t)) ht
  unfold val
  rw [dif_pos hz, dif_pos ht]
  exact hz'.symm

end Q484.Mixed
