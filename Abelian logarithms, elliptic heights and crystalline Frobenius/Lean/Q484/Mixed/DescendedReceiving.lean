import Q484.Mixed.DescendedAxes
import Q484.AddGauss.Translation
import Q484.AddGauss.Collect
import Q484.AddGauss.Transport
import Q484.AddGauss.AxisUnique

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.AddGauss
noncomputable section
attribute [local instance] chartAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem descended_receiving (p : ℕ) [Fact p.Prime]
    {K : Type} [Field K] (L : Type) [NontriviallyNormedField L] [CompleteSpace L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (e : (Fin n → L) → E.ambientPoints L) (he : ContinuousAt e 0) (he0 : e 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2)
    (hd : HasFDerivAt (E.ambientCoord c ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0)
    (han : AnalyticAt L (E.ambientCoord c ∘ e) 0)
    {σ : Type} [Fintype σ] {d : fieldSource L ⟶ ambientBase E.total L}
    (D : RegularChart (ambientBase E.total L) d σ) (hD : IsAffineOpen D.U)
    (w : σ → ℝ) (hw : ∀ j, 0 < w j)
    (gen : Function.Surjective (MvPolynomial.aeval (R := L) D.coord))
    {U : Type} (val : E.ambientPoints L → U → L) (D₀ : Fin n → U → U)
    (X₀ : σ → U) (scale : ℕ → U → U)
    (hK : ∀ i (y : E.ambientPoints L), pointSupport _ (ambientAddEquiv E.total L y).toMul ∈ D.U →
      ∀ s, HasDerivAt (fun t => val (y + e (Pi.single i t)) s) (val y (D₀ i s)) 0)
    (hx : ∀ i (y : E.ambientPoints L) (hy : pointSupport _ (ambientAddEquiv E.total L y).toMul ∈ D.U),
      D.evalK (ambientAddEquiv E.total L y).toMul hy i = val y (X₀ i))
    (hscale : ∀ (m : ℕ) (y : E.ambientPoints L), pointSupport _ (ambientAddEquiv E.total L y).toMul ∈ D.U →
      ∀ g, val y (scale m g) = (m.factorial : L)⁻¹ * val y g) :
    ∃ r : ℝ, 0 < r ∧ ∀ (y : E.ambientPoints L)
      (hy : pointSupport _ (ambientAddEquiv E.total L y).toMul ∈ D.U),
      (∀ i, ‖D.evalK (ambientAddEquiv E.total L y).toMul hy i‖ ≤ w i) →
      ∃ hm : ∀ z : Fin n → L, ‖z‖ ≤ r →
        pointSupport _ (ambientAddEquiv E.total L (y + e z)).toMul ∈ D.U,
      ∀ i, let b := fun m => val y (orderedDeriv (fun j k f => scale k ((D₀ j)^[k] f)) m (X₀ i)); (∀ m, ‖b m‖ * r ^ (∑ j, m j) ≤ w i) ∧
        ∀ z : Fin n → L, ∀ hz : ‖z‖ ≤ r,
        Summable (fun m => ‖b m * ∏ j, z j ^ m j‖) ∧
        D.evalK (ambientAddEquiv E.total L (y + e z)).toMul (hm z hz) i =
          ∑' m, b m * ∏ j, z j ^ m j := by
  classical
  let u := fun y => (ambientAddEquiv E.total L y).toMul
  let S := fun y => ∃ h : pointSupport _ (u y) ∈ D.U, ∀ i, ‖D.evalK (u y) h i‖ ≤ w i
  let v := fun y (f : Γ((ambientBase E.total L).left,D.U)) =>
    if h : pointSupport _ (u y) ∈ D.U then chartEvaluation D (u y) h f else 0
  have bound : ∀ y, S y → ∀ f s, ChartBound (K := L) D.coord w f s → ‖v y f‖ ≤ s := by
    rintro y ⟨hy,hb⟩ f s h
    unfold v
    rw [dif_pos hy]
    exact chartBound_eval (local_norm p L).2.1 (chartEvaluation D (u y) hy) hb h
  choose a B r hr h0 hcont hadd hder const leib rec' using fun i =>
    transportAxis p L E c hc i D hD w hw gen
  have step (i : Fin n) : ∀ᶠ z : L in 𝓝 0, ∀ y, S y →
      S (y + e (Pi.single i z)) ∧ ∀ f, v (y + e (Pi.single i z)) f =
      ∑' m : ℕ, v y (algebraMap L _ (m.factorial : L)⁻¹ * (B i)^[m] f) * z ^ m := by
    have hh : ∀ᶠ t in 𝓝 (0 : L × L), a i (t.1 + t.2) = a i t.1 + a i t.2 := by
      filter_upwards [Metric.ball_mem_nhds (0 : L × L) (hr i)] with t ht
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at ht
      exact hadd i _ _ ht.1 ht.2
    have eq := axis_unique p E c hc e he he0 ha hd han i (a i) (hcont i) (h0 i) hh (hder i)
    filter_upwards [eq, Metric.ball_mem_nhds (0 : L) (hr i)] with z hz hm
    rw [← hz]
    rintro y ⟨hy,hb⟩
    rw [Metric.mem_ball, dist_zero_right] at hm
    obtain ⟨ht,htb,htv⟩ := rec' i y hy hb z hm
    refine ⟨⟨ht,htb⟩, fun f => ?_⟩
    have ht' : pointSupport _ (u (y + a i z)) ∈ D.U := ht
    simp only [v, dif_pos ht', dif_pos hy]
    exact htv f
  have hx' (i : σ) (y : E.ambientPoints L) (hy : S y) : v y (D.coord i) = val y (X₀ i) := by
    unfold v
    rw [dif_pos hy.choose]
    exact hx i y hy.choose
  have scale' (m : ℕ) (f : Γ((ambientBase E.total L).left,D.U)) (g : U)
      (h : ∀ y, S y → v y f = val y g) (y : E.ambientPoints L) (hy : S y) :
      v y (algebraMap L _ (m.factorial : L)⁻¹ * f) = val y (scale m g) := by
    rw [hscale m y hy.choose, ← h y hy]
    unfold v
    rw [dif_pos hy.choose, dif_pos hy.choose, map_mul, AlgHom.commutes]
    rfl
  obtain ⟨δ,hδ,H⟩ := descended_axes p D.coord w hw gen S v bound e (collect_axes e he0 ha)
    B const leib step val D₀ X₀ scale (fun i y hy => hK i y hy.choose) hx' scale'
  refine ⟨δ,hδ,fun y hy hb => ?_⟩
  obtain ⟨hm,hg⟩ := H y ⟨hy,hb⟩
  refine ⟨fun z hz => (hm z hz).choose, fun i => ?_⟩
  refine ⟨(hg i).1,fun z hz => ⟨((hg i).2 z hz).1,?_⟩⟩
  have h := ((hg i).2 z hz).2
  dsimp only [v] at h
  rw [dif_pos (hm z hz).choose] at h
  exact h

end
end Q484.Mixed
