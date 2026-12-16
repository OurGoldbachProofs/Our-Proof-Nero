import Q484.Local.DiscSpecializedClose
import Q484.Local.DiscParameterDescent
import Q484.PositiveSection.ZeroQEnvelope
import Q484.Local.ReceiveRatio

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase MvPolynomial Q484.PositiveSection

set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem discLogFamilyExact {K F L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field F] [NumberField F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [CharZero L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] [NormedAlgebra ℚ_[p] L]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (hs : ∀ w a, ‖σ w a‖ = ‖algebraMap F (receiveField F p place w) a‖)
    {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {C : RegularChart E.total base ρ} {H δ : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C H δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ)
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (log : E.points →+ (Fin n → L)) (hlog : E.normalizedLog p params log) (R : E.points)
    (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)
    (accept : ↥(primesOverFinset place (𝓞 F)) → FullGrid (Fin n) N → Prop)
    (zero : ep 0 = 0)
    (marked : ∀ w x, receivingPoints E (σ w) (gridBlock Q label x none) =
      receivingPoints E (σ w) (gridBlock 0 label (discShear (b w) x) none) +
        ep (((x.1.val : L)/N) • log R))
    (add : ∀ a b : Fin n → L, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ep (a+b) = ep a + ep b)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hn : ¬p ∣ N) (hv : ‖log R‖ < δ/2)
    (ry : ∀ w y, accept w y → ∀ j, rowBound E C.U C.coord H
      (receivingPoints E (σ w) (gridBlock 0 label y j)))
    (rx : ∀ w x, accept w (discShear (b w) x) → ∀ j, rowBound E C.U C.coord H
      (receivingPoints E (σ w) (gridBlock Q label x j))) :
    ∃ z : ∀ w, Fin n → receiveField F p place w,
      (∀ w, ∃ φ : receiveField F p place w →+* L, Isometry φ ∧
        (∀ a, φ (algebraMap F (receiveField F p place w) a) = σ w a) ∧ φ ∘ z w = log R) ∧
      (∀ w i, ‖z w i‖ ≤ δ/2) ∧
      ∀ (U : Type) (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
        (bits : U → ℕ) (bitsMax d A J : ℕ) (prec : ℝ) (root : F), root ^ 2 = -1 →
        (∀ u, bits u ≤ bitsMax) →
        (∀ u m, ∃ a c : ℤ, (2:F)^(bits u) * (q u).coeff m = (a:F) + (c:F) * root) →
        (∀ u, (q u).totalDegree ≤ d) →
        (bitsMax:ℝ)*Real.log 2 + d*Real.log (max 1 H) + J*Real.log (1/δ) +
          40*prec*Real.log 2 ≤ ((A:ℝ)+1)*Real.log 2 →
        ∀ w u y, accept w (discShear (b w) y) → ∀ j, (∑ t, j t) ≤ J →
          ‖eval (z w) (MvPolynomial.map (algebraMap F (receiveField F p place w)) (zeroSpecialize
            (discLetter h C label (h.symm (.inl ())) (shiftBlock h) D (q u) A J (discShear (b w) y) j))) -
              algebraMap F (receiveField F p place w) (letterCoeff (q u)
                (letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h) D y) j)‖ ≤
            (2:ℝ)^(-40*prec) := by
  have hc (w) (a : F) (ha : ‖σ w a‖ ≤ 1) : (vPrime (NeZero.ne place) w).valuation F a ≤ 1 :=
    receive_compatible F p place w a ((hs w a).symm.le.trans ha)
  choose φ hi ha hparam using fun w =>
    discLogDescentPadic p place w (σ w) (hc w) E params log hlog R
  choose z hz hfull using hparam
  have hsmall (i) : ‖log R i‖ ≤ δ/2 := (norm_le_pi_norm (log R) i).trans hv.le
  refine ⟨z, fun w => ⟨φ w, hi w, ha w, hz w⟩, ?_, ?_⟩
  · intro w i
    have he : φ w (z w i) = log R i := congrFun (hz w) i
    rw [← dist_zero_right, ← (hi w).dist_eq, map_zero, he, dist_zero_right]
    exact hsmall i
  intro U q bits bitsMax d A J prec root hr hb hden hdeg budget w u
  have ht (i : Fin N) : ‖(i.val : L)/N‖ ≤ 1 := by
    have hh : ‖σ w ((i.val : F)/N)‖ ≤ 1 := by
      rw [hs]
      exact receiveRatio F p place w _ _ hn
    simpa only [map_div₀,map_natCast] using hh
  exact discSpecializedClose ctrl hD τ (σ w) h Q label (b w) (accept w) (log R) zero
    (marked w) add ultra hd hd1 ht hsmall (ry w) (rx w) (q u) bitsMax d A J prec
    (zeroQReceiving p place σ hs q bits bitsMax root hr hb hden w u)
    (hdeg u) budget (φ w) (hi w) (ha w) (z w) (hz w)

theorem discLogFamily {K F L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field F] [NumberField F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [CharZero L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] [NormedAlgebra ℚ_[p] L]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (hs : ∀ w a, ‖σ w a‖ = ‖algebraMap F (receiveField F p place w) a‖)
    {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {C : RegularChart E.total base ρ} {H δ : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C H δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ)
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (log : E.points →+ (Fin n → L)) (hlog : E.normalizedLog p params log) (R : E.points)
    (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)
    (accept : ↥(primesOverFinset place (𝓞 F)) → FullGrid (Fin n) N → Prop)
    (zero : ep 0 = 0)
    (marked : ∀ w x, receivingPoints E (σ w) (gridBlock Q label x none) =
      receivingPoints E (σ w) (gridBlock 0 label (discShear (b w) x) none) +
        ep (((x.1.val : L)/N) • log R))
    (add : ∀ a b : Fin n → L, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ep (a+b) = ep a + ep b)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hn : ¬p ∣ N) (hv : ‖log R‖ < δ/2)
    (ry : ∀ w y, accept w y → ∀ j, rowBound E C.U C.coord H
      (receivingPoints E (σ w) (gridBlock 0 label y j)))
    (rx : ∀ w x, accept w (discShear (b w) x) → ∀ j, rowBound E C.U C.coord H
      (receivingPoints E (σ w) (gridBlock Q label x j))) :
    ∃ z : ∀ w, Fin n → receiveField F p place w, (∀ w i, ‖z w i‖ ≤ δ/2) ∧
      ∀ (U : Type) (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
        (bits : U → ℕ) (bitsMax d A J : ℕ) (prec : ℝ) (root : F), root ^ 2 = -1 →
        (∀ u, bits u ≤ bitsMax) →
        (∀ u m, ∃ a c : ℤ, (2:F)^(bits u) * (q u).coeff m = (a:F) + (c:F) * root) →
        (∀ u, (q u).totalDegree ≤ d) →
        (bitsMax:ℝ)*Real.log 2 + d*Real.log (max 1 H) + J*Real.log (1/δ) +
          40*prec*Real.log 2 ≤ ((A:ℝ)+1)*Real.log 2 →
        ∀ w u y, accept w (discShear (b w) y) → ∀ j, (∑ t, j t) ≤ J →
          ‖eval (z w) (MvPolynomial.map (algebraMap F (receiveField F p place w)) (zeroSpecialize
            (discLetter h C label (h.symm (.inl ())) (shiftBlock h) D (q u) A J (discShear (b w) y) j))) -
              algebraMap F (receiveField F p place w) (letterCoeff (q u)
                (letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h) D y) j)‖ ≤
            (2:ℝ)^(-40*prec) := by
  obtain ⟨z, _, rest⟩ := discLogFamilyExact p place σ hs ctrl hD τ h Q label log hlog R
    b accept zero marked add ultra hd hd1 hn hv ry rx
  exact ⟨z, rest⟩

end Q484.Local
