import Q484.Signed.CMMarkField
import Q484.Division.Receive
import Q484.HeightGrid.SeriesBudget

namespace Q484.Signed
open Q484.Crystal Q484.Height Q484.HeightGrid Q484.Readout Q484.Division
  MvPolynomial NumberField IsDedekindDomain

variable {I J F X Y Term L : Type} [Field F] [NormedField L] [CharZero L]
    [CompleteSpace L] [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 2400000 in
theorem cm_mark_transport_one {M : Type} [NormedField M] [CharZero M] [IsUltrametricDist M]
    (ρ : L →+* M) (hρ : Isometry ρ) (σ : F →+* L) (τ : F →+* M) (hσ : ρ.comp σ = τ)
    (x : MarkParam I J → L) (y : MarkParam I J → M) (hy : ρ ∘ x = y)
    (r : ℕ) (series : X → Y → Word I J r → MarkSeries I J F Term)
    (c₀ : I → F) (A : Matrix X Y F) (R : MarkParam I J → ℝ)
    (b decay : ℝ) (hdecay : 0 < decay) (pos : ∀ i, 0 ≤ R i)
    (hx : ∀ j, ‖x (.inl j)‖ ≤ R (.inl j) * (2 : ℝ)^(-decay))
    (hc : ∀ i, ‖σ (c₀ i)‖ ≤ R (.inr i) * (2 : ℝ)^(-decay))
    (coeff : ∀ i j w h, ∀ k ∈ (series i j w).terms h,
      ‖eval x (MvPolynomial.map σ ((series i j w).jet h k))‖ *
        ∏ l, R ((series i j w).index h k l) ≤ (2 : ℝ)^b)
    (hA : ∀ i j, σ (A i j) = ∑ w,
      (∑' h, eval x (MvPolynomial.map σ ((series i j w).layer c₀ h))) *
        pureCoordinates (2*r) (direction I J L) w) :
    (∀ j, ‖y (.inl j)‖ ≤ R (.inl j) * (2 : ℝ)^(-decay)) ∧
    (∀ i, ‖τ (c₀ i)‖ ≤ R (.inr i) * (2 : ℝ)^(-decay)) ∧
    (∀ i j w h, ∀ k ∈ (series i j w).terms h,
      ‖eval y (MvPolynomial.map τ ((series i j w).jet h k))‖ *
        ∏ l, R ((series i j w).index h k l) ≤ (2 : ℝ)^b) ∧
    ∀ i j, τ (A i j) = ∑ w,
      (∑' h, eval y (MvPolynomial.map τ ((series i j w).layer c₀ h))) *
        pureCoordinates (2*r) (direction I J M) w := by
  have hn (a : L) : ‖ρ a‖ = ‖a‖ := by
    simpa only [map_zero,dist_zero_right] using hρ.dist_eq a 0
  have ultra (a b : L) : ‖a+b‖ ≤ max ‖a‖ ‖b‖ := by
    simpa only [← map_add,hn] using IsUltrametricDist.norm_add_le_max (ρ a) (ρ b)
  have he (P : MvPolynomial (MarkParam I J) F) :
      ρ (eval x (MvPolynomial.map σ P)) = eval y (MvPolynomial.map τ P) := by
    rw [eval_map,eval_map,eval₂_comp_left,hσ,hy]
  have hc' (a : F) : ρ (σ a) = τ a := DFunLike.congr_fun hσ a
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    rw [← hy,Function.comp_apply,hn]
    exact hx j
  · intro i
    rw [← hc',hn]
    exact hc i
  · intro i j w h k hk
    rw [← he,hn]
    exact coeff i j w h k hk
  intro i j
  rw [← hc',hA,map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have bound (h : ℕ) :
      ‖eval x (MvPolynomial.map σ ((series i j w).layer c₀ h))‖ ≤
        (2 : ℝ)^b * ((2 : ℝ)^(-decay))^h :=
    markedCoordinate_gauss ultra h ((series i j w).terms h) ((series i j w).jet h)
      c₀ ((series i j w).index h) σ x _ _ (by positivity) (by positivity) R pos hx hc
      (coeff i j w h)
  have conv : Summable (fun h => eval x (MvPolynomial.map σ ((series i j w).layer c₀ h))) :=
    ((summable_geometric_of_lt_one (by positivity) (gainRatio_lt_one hdecay)).mul_left
      ((2 : ℝ)^b)).of_norm_bounded bound
  have hsum := conv.hasSum.map ρ hρ.continuous
  have hdir (k : Col I J) : ρ (direction I J L k) = direction I J M k := by
    cases k <;> simp [direction,rawFrame,Matrix.one_apply,apply_ite]
  rw [map_mul,← hsum.tsum_eq]
  simp only [Function.comp_apply,he,pureCoordinates,map_prod,hdir]

set_option maxHeartbeats 3500000 in
theorem cm_mark_transport [NumberField F] {Base : Type} [Field Base] [NumberField Base]
    [Algebra Base F] {K : Type} [Field K] [CharZero K]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (x : MarkParam I J → K)
    (φ : ↥(primesOverFinset place (𝓞 F)) → (↥(cmMarkField x) →ₐ[ℚ] L))
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →+* L))
    (ρ : ∀ v, L →+* receiveField F p place v) (hiso : ∀ v, Isometry (ρ v))
    (hσ : ∀ v, (ρ v).comp (σ v) = algebraMap F (receiveField F p place v))
    (r : ℕ) (series : Ideal (𝓞 F) → X → Y → Word I J r → MarkSeries I J F Term)
    (c₀ : I → F) (A : Matrix X Y F)
    (R₀ : ↥(primesOverFinset place (𝓞 F)) → MarkParam I J → ℝ)
    (b decay : ℝ) (hdecay : 0 < decay) (pos₀ : ∀ v i, 0 ≤ R₀ v i)
    (hx : ∀ v j, ‖φ v (cmMarkLift x (.inl j))‖ ≤ R₀ v (.inl j) * (2 : ℝ)^(-decay))
    (hc : ∀ v i, ‖σ v (c₀ i)‖ ≤ R₀ v (.inr i) * (2 : ℝ)^(-decay))
    (coeff : ∀ (v : ↥(primesOverFinset place (𝓞 F))) i j w h,
      ∀ k ∈ (series v.val i j w).terms h,
      ‖eval (φ v ∘ cmMarkLift x) (MvPolynomial.map (σ v) ((series v.val i j w).jet h k))‖ *
        ∏ l, R₀ v ((series v.val i j w).index h k l) ≤ (2 : ℝ)^b)
    (hA : ∀ v i j, σ v (A i j) = ∑ w,
      (∑' h, eval (φ v ∘ cmMarkLift x) (MvPolynomial.map (σ v)
        ((series v.val i j w).layer c₀ h))) * pureCoordinates (2*r) (direction I J L) w) :
    let emb := fun v => (ρ v).toRatAlgHom.comp (φ v)
    (∀ v j, ‖emb v (cmMarkLift x (.inl j))‖ ≤ R₀ v (.inl j) * (2 : ℝ)^(-decay)) ∧
    (∀ v i, ‖algebraMap F (receiveField F p place v) (c₀ i)‖ ≤ R₀ v (.inr i) * (2 : ℝ)^(-decay)) ∧
    (∀ (v : ↥(primesOverFinset place (𝓞 F))) i j w h,
      ∀ k ∈ (series v.val i j w).terms h,
      ‖eval (emb v ∘ cmMarkLift x) (MvPolynomial.map (algebraMap F (receiveField F p place v))
        ((series v.val i j w).jet h k))‖ * ∏ l, R₀ v ((series v.val i j w).index h k l) ≤ (2 : ℝ)^b) ∧
    ∀ v i j, algebraMap F (receiveField F p place v) (A i j) = ∑ w,
      (∑' h, eval (emb v ∘ cmMarkLift x) (MvPolynomial.map (algebraMap F (receiveField F p place v))
        ((series v.val i j w).layer c₀ h))) *
      pureCoordinates (2*r) (direction I J (receiveField F p place v)) w := by
  intro emb
  have one (v : ↥(primesOverFinset place (𝓞 F))) :=
    cm_mark_transport_one (ρ v) (hiso v) (σ v) (algebraMap F (receiveField F p place v))
      (hσ v) (φ v ∘ cmMarkLift x) (emb v ∘ cmMarkLift x) rfl r (series v.val) c₀ A (R₀ v)
      b decay hdecay (pos₀ v) (hx v) (hc v) (coeff v) (hA v)
  exact ⟨fun v => (one v).1, fun v => (one v).2.1, fun v => (one v).2.2.1,
    fun v => (one v).2.2.2⟩

end Q484.Signed
