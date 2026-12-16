import Q484.Local.ZeroGridPolynomial

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
open Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Smooth
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n N : ℕ}
    [NeZero N] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) (c : E.parameters (Fin n)) (good : chartGood c)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (ψ : L →ₐ[K] ℂ)
    {D D' : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (hd : SectionDirectionsL (E := E) C c good D)
    (hd' : SectionDirectionsL (E := E) C c good D')

include hexp ψ hd hd' in
theorem sectionJet_unique (x : fieldRows E.total L)
    (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) (s : Γ(E.total.left,C.U)) :
    sectionJet C D x hx s = sectionJet C D' x hx s := by
  have series (δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
      (hδ : SectionDirectionsL (E := E) C c good δ) :=
    sectionJet_hasSum C hexp (baseCoordinates ℂ c good) δ (by
      intro y hy a i
      have hw : baseTangentBasis ℂ c good i = (baseCoordinates ℂ c good).symm (Pi.single i 1) := by
        change (baseCoordinates ℂ c good).symm (Pi.basisFun ℂ (Fin n) i) = _
        rw [Pi.basisFun_apply]
      rw [← hw]
      exact hδ.2 ℂ y hy a i) ψ x hx s
  obtain ⟨r,hr,h⟩ := series D hd
  obtain ⟨r',hr',h'⟩ := series D' hd'
  let t := min r r' / 2
  have ht : 0 < t := half_pos (lt_min hr hr')
  let b := fun k : Fin n → ℕ =>
    (ψ (sectionJet C D x hx s k) - ψ (sectionJet C D' x hx s k)) * (t : ℂ) ^ (∑ i, k i)
  have hs (v : Fin n → ℂ) (hv : ∀ l, ‖v l‖ = 1) :
      HasSum (fun k => b k * ∏ l, v l ^ k l) (0 : ℂ) := by
    let z := fun i => (t : ℂ) * v i
    have hz : ‖z‖ < min r r' := by
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg ht.le).mpr ?_) (half_lt_self (lt_min hr hr'))
      intro i
      simp [z, norm_mul, hv, Real.norm_eq_abs, abs_of_pos ht]
    simpa only [z, b, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      sub_mul, mul_assoc, Pi.sub_apply, sub_self] using
      (h z (lt_min_iff.mp hz).1).sub (h' z (lt_min_iff.mp hz).2)
  have hc : Summable (fun k => ‖b k‖) := by
    simpa using (hs (fun _ => 1) (by simp)).summable.norm
  funext k
  have hb := polycircle_series_coeff_le b k (fun _ => 0) hc hs
    (show ∀ v : Fin n → ℂ, (∀ l, ‖v l‖ = 1) → ‖(0 : ℂ)‖ ≤ 0 from by simp)
  have hz : b k = 0 := norm_le_zero_iff.mp hb
  exact ψ.injective (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne'))))

include hexp ψ hd hd' in
theorem letterCoordinates_unique {l : ℕ} (Q : fieldRows E.total L)
    (label : (Fin n → ZMod N) →+ fieldRows E.total L) (i : Fin l)
    (e : Option (Fin n) → Fin n ↪ Fin l) (x : FullGrid (Fin n) N) :
    letterCoordinates C Q label i e D x = letterCoordinates C Q label i e D' x := by
  by_cases h : chartKeep C Q label x
  · simp only [letterCoordinates, dif_pos h, sectionJet_unique C c good hexp ψ hd hd']
  · simp only [letterCoordinates, dif_neg h]

end Q484.Local
namespace Q484.Main
open Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Local
set_option maxHeartbeats 4200000 in
theorem polynomialRowBits.uniformJet {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field L] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {ρ : Type} [Fintype ρ] {x₀ : fieldSource K ⟶ E.total}
    (C : RegularChart E.total x₀ ρ) (params : E.parameters (Fin n)) (good : chartGood params)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    {l : ℕ} (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    {S : Finset (Fin l → ℕ)} {Y : Type} (idx : Y ≃ FullGrid (Fin n) N × ↥S)
    (M bitsMax D₀ d : ℕ) (Q₀ : ℝ) (im : K) (r₀ : ℝ) (raw : Matrix Y Y L) (ψ : L →ₐ[K] ℂ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (hΔ : SectionDirectionsL (E := E) C params good Δ)
    (hp : polynomialRowBits C params good Q label i e idx M bitsMax D₀ d Q₀ im r₀ raw) :
    let D := ((n+1) * (D₀ + d + 2) + 2) * (M + 1)
    let B := Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M)

    ∃ bits : ℕ, bits ≤ bitsMax ∧


      ∃ q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) L,
        raw = shiftedJet S idx 1 (fun x => letterCoeff q
          (letterCoordinates C Q label i e (fun j => Δ j) x)) ∧
        (∀ Δ₀, SectionDirectionsL (E := E) C params good Δ₀ → ∀ x,
          letterCoeff q (letterCoordinates C 0 label i e Δ₀ x) =
          letterCoeff q (letterCoordinates C 0 label i e Δ x)) ∧
        q.totalDegree ≤ D ∧
        (∀ (τ : L →+* ℂ) j, ‖τ (q.coeff j)‖ ≤ B * Real.exp r₀ + 2 / (2 : ℝ)^bits) ∧
        ∀ j, ∃ l m : ℤ, (2 : L)^bits * q.coeff j = (l : L) + (m : L) * algebraMap K L im := by
  obtain ⟨bits,hbits,δ,hδ,q,hraw,hq⟩ := polynomialRowBits.extractJet C params good Q label
    i e idx M bitsMax D₀ d Q₀ im r₀ raw ψ.toRingHom hp
  refine ⟨bits,hbits,q,?_,fun Δ₀ h₀ x => congrArg (letterCoeff q)
    (letterCoordinates_unique C params good hexp ψ h₀ hΔ 0 label i e x),hq⟩
  simpa only [letterCoordinates_unique C params good hexp ψ hδ hΔ] using hraw

end Q484.Main

