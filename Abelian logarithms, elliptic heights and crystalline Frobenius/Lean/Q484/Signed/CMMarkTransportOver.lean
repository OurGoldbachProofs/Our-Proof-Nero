import Q484.Signed.CMMarkTransport

namespace Q484.Signed
open Q484.Crystal Q484.Height Q484.HeightGrid Q484.Readout Q484.Division
  MvPolynomial NumberField IsDedekindDomain

variable {I J F X Y Term : Type} [Field F] [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 3500000 in
theorem cm_mark_transport_over [NumberField F] {Base : Type} [Field Base] [NumberField Base]
    [Algebra Base F] {K : Type} [Field K] [CharZero K]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (x : MarkParam I J → K)
    (L : ↥(primesOverFinset place (𝓞 F)) → Type)
    [∀ v, NormedField (L v)] [∀ v, CharZero (L v)] [∀ v, CompleteSpace (L v)]
    (φ : ∀ v, ↥(cmMarkField x) →ₐ[ℚ] L v)
    (σ : ∀ v, F →+* L v)
    (ρ : ∀ v, L v →+* receiveField F p place v) (hiso : ∀ v, Isometry (ρ v))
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
        ((series v.val i j w).layer c₀ h))) * pureCoordinates (2*r) (direction I J (L v)) w) :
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

