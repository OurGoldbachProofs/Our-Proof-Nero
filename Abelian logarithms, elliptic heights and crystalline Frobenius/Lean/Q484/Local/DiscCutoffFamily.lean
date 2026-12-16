import Q484.Criterion.DiscFactorInputs
import Q484.Criterion.DiscMasks
import Q484.Local.DiscParameterDegree
import Q484.Local.DiscCutoffBudget
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
open Q484.Criterion
open Q484.Local Q484.Smooth
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase MvPolynomial Q484.PositiveSection

set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem discCutoffFamily {K F L : Type} [Field K] [NumberField K] [Algebra K ℂ]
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
    (hH : 0 < H)
    (rx : ∀ w x, accept w (discShear (b w) x) → ∀ j, rowBound E C.U C.coord H
      (receivingPoints E (σ w) (gridBlock Q label x j))) :
    ∃ z : ∀ w, Fin n → receiveField F p place w,
      (∀ w, ∃ φ : receiveField F p place w →+* L, Isometry φ ∧
        (∀ a, φ (algebraMap F (receiveField F p place w) a) = σ w a) ∧ φ ∘ z w = log R) ∧
      (∀ w i, ‖z w i‖ ≤ δ/2) ∧
      ∀ (U : Type) (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
        (bits : U → ℕ) (bitsMax d J : ℕ) (prec : ℝ) (root : F), 0 ≤ prec → root ^ 2 = -1 →
        (∀ u, bits u ≤ bitsMax) →
        (∀ u m, ∃ a c : ℤ, (2:F)^(bits u) * (q u).coeff m = (a:F) + (c:F) * root) →
        (∀ u, (q u).totalDegree ≤ d) →
        let A := discCutoff bitsMax d J H δ prec
        let cost := discCutoffCost H δ * ((bitsMax:ℝ)+d+J+prec+1)
        let Brecv := (bitsMax:ℝ)*Real.log 2 + (d:ℝ)*Real.log (max 1 H) + ((A+J:ℕ):ℝ)*Real.log (1/δ)
        ((3*A+2*J:ℕ):ℝ) ≤ cost ∧ 0 ≤ Brecv ∧ Brecv ≤ cost ∧
        (∀ u y j, (zeroSpecialize (discLetter h C label (h.symm (.inl ())) (shiftBlock h)
          D (q u) A J y j)).totalDegree ≤ 3*A+2*J) ∧
        (∀ (v : ↥(receivingPlaces F place)) y, accept ((receivingIndex F place).symm v) y →
          ∀ u, ∀ j ∈ jetIndices l J, ∀ m,
          v.val ((discLetter h C label (h.symm (.inl ())) (shiftBlock h) D (q u) A J y j).coeff m)
            ≤ Real.exp (receivingCost p Brecv v.val)) ∧
        ∀ w u y, accept w (discPermutation b w.val y) → ∀ j, (∑ t, j t) ≤ J →
          ‖eval (z w) (MvPolynomial.map (algebraMap F (receiveField F p place w)) (zeroSpecialize
            (discLetter h C label (h.symm (.inl ())) (shiftBlock h) D (q u) A J (discPermutation b w.val y) j))) -
              algebraMap F (receiveField F p place w) (letterCoeff (q u)
                (letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h) D y) j)‖ ≤
            (2:ℝ)^(-40*prec) := by
  obtain ⟨z,hφ,hz,hclose⟩ := discFactorInputs p place σ hs ctrl hD τ h Q label log hlog R b accept zero
    marked add ultra hd hd1 hn hv ry hH rx
  refine ⟨z,hφ,hz,?_⟩
  intro U q bits bitsMax d J prec root hp hr hb hden hdeg A cost Brecv
  obtain ⟨hB,hcoeff,he⟩ := hclose U q bits bitsMax d A J prec root hr hb hden hdeg
    (discCutoffBudget bitsMax d J H δ prec)
  obtain ⟨ht,hc⟩ := discCutoffBounds bitsMax d J H δ prec hd hd1 hp
  refine ⟨ht,hB,hc,?_,hcoeff,?_⟩
  · intro u y j
    apply (zeroSpecialize_degree _).trans
    unfold discLetter
    split
    · exact (discParameterDegree h _ A J _ j).trans (by omega)
    · simp
  intro w u y
  rw [discPermutation_apply]
  exact he w u y

end Q484.Local
