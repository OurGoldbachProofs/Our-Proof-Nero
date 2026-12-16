import Q484.ChartPhysical.Canonical
import Q484.ChartPhysical.Interpolation
import Q484.ChartPhysical.SignedSample
import Q484.ChartPhysical.SignedHeight
import Q484.NodeVary.JetPairing
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.ChartPhysical
open Q484.Main Q484.Compression Q484.Corners
open Q484.Readout Q484.Scales Topology
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] VectorExtension.ambientTopology
set_option maxRecDepth 4096

open Q484.Upper Q484.Division
variable {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (eₚ : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ) (B : ℝ)
    {k : ℕ} {m : ℕ → ℕ} {D : ℕ → IntermediateField K Ω}
    {Q : ∀ r, fieldRows E.total (D r)}
    {label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)}


open Q484.MovingCompare IsDedekindDomain
open scoped Fin.CommRing


open Q484.FourierCut Q484.Tubes Q484.Stopping
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 80000
set_option Elab.async false
open Q484.General Q484.Criterion Q484.Tensor Q484.ReceivingFull
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
set_option linter.unusedVariables false

/-- Localization is uniform over signed polynomial boxes. The restriction
of a complex embedding of the division field is not fixed here. -/
def EverySample (aux : ℕ → ℕ) (α : ℝ) (d₀ : ℕ) (k : ℕ) (seq : ℕ → ℕ) : Prop :=
    ∀ emb : K →+* ℂ, letI := emb.toAlgebra
    ∀ (ex : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ),
      complexExponential E ex → Function.Surjective ex →
    ∀ (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
      (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
      {Idx : Type} [Fintype Idx] (f : A.variety.left ⟶ space Idx K) (i : Idx),
      f ⁻¹ᵁ U K i ≠ ⊥ → (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U →
      (∀ z : Fin n → ℂ, ex (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) →
      ∀ (a₀ d : ℕ) (B : ℝ), 0 ≤ B →
      ∃ e₁ e₂ : ℕ, 0 < e₁ ∧ ∀ᶠ b : ℕ in atTop, ∀ T : ℝ, 0 ≤ T → ∀ᶠ j in atTop,
        SignedGrid ex e t C (seq j) (aux j) k α d₀ k a₀ d B e₁ e₂ b T ∧
        ∀ z : Fin n → ℤ, 
          let y := fun i => (z i : ℂ)
          let M := shiftBasisMatrix (flattenShift n) e t (t.symm y)
          M.submatrix (sampleIndex n) (sampleIndex n) =
            (periodDiagonal (2 * Real.pi * Complex.I)
              ((2 * (Real.pi : ℂ) * Complex.I) • LinearMap.toMatrix' (e.trans t).symm.toLinearMap) *
              jetMatrix y).transpose

theorem everySample (aux : ℕ → ℕ) (α : ℝ) (d₀ : ℕ) (h : PaperScale m aux)
    (hp : 2 ≤ k) (ha : 0 < α) : EverySample (n := n) E C aux α d₀ k m := by
  intro emb
  letI := emb.toAlgebra
  intro ex hex hs e t Idx _ f i hi hC ker a₀ d B hB
  obtain ⟨e₁,e₂,he,run⟩ := signedGrid hex hs e t f i hi C hC h hp ha.le d₀ k a₀ d ker hB
  refine ⟨e₁,e₂,he,?_⟩
  filter_upwards [run] with b hb
  intro T hT
  filter_upwards [hb T hT] with j hj
  refine ⟨hj,?_⟩
  intro z y M
  rw [← jetOrbit]
  ext i j
  exact signedSample_entry e t y i j

/-- The same family supplies both estimates before choosing a node box.
The analytic conclusion at complex embeddings applies uniformly to every
polynomial of the displayed mass and degree. -/
def JetInterpolation (im : K) (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (α : ℝ)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (height c b₁ e₁ : ℕ) (B H₀ G₁ radius rad Hw : ℝ) : Prop :=
    let t := baseCoordinates ℂ params good
    let g := Module.finrank K (lieSpace A.variety A.origin)
    let l := Fintype.card (Fin 1 × Letter (Fin n))
    let h := flattenShift n
    ∃ D₁ : Matrix (Fin l) (Fin l) ℂ, D₁ * shiftBasisMatrix h period t mark = 1 ∧
    ∃ (cc d₀ D₀ d w₀ : ℕ) (Q₀ : ℝ), k+75 ≤ d₀ ∧ 1 ≤ Q₀ ∧
    EverySample (n := n) E C aux α d₀ k m ∧
    let a := d₀+2+(62*(g+1)+4)
    let expo := 3*(((g:ℝ)+5)*65)+1
    ∀ᶠ b₀ : ℕ in atTop, ∀ T : ℝ, 0 ≤ T →
    let s := ((d₀+6:ℕ):ℝ)+1+T+(k:ℝ)+70+((b₀:ℝ)+1)+1
    ∀ C₀ : ℝ, s+20 ≤ C₀ → ∀ᶠ j in atTop,
    Stage (k := k) C params good period mark Δ p place d₀ g cc (aux j) (m j)
      height c b₁ e₁ a α expo B H₀ G₁ radius rad Hw D₀ d w₀ Q₀ ∧ im^2 = -1 ∧
    (let R := smoothR (m j)
     let P := precision α (m j) (aux j)
     let M := ⌈precision 0 (m j) (aux j) * R^((d₀+1:ℕ):ℝ)⌉₊
     let J := m j * ⌈R⌉₊^(k+65)
     let deg := ((n+1)*(D₀+d+2)+2)*(M+1)
     let bits := deg*(Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) + w₀*⌈Real.logb 2 R⌉₊)+1+M/2+1
     let Hq := (bits : ℝ)*Real.log 2 + Real.log (max 1
        (Real.exp (((↑(n+1:ℕ):ℝ)*(3+Real.log Q₀)+2)*M)*Real.exp ((m j:ℝ)*R)+2))
     ∀ {F U : Type} [Field F] [NumberField F]
        (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F),
        (∀ u, (q u).totalDegree ≤ deg) →
        (∀ (ψ : F →+* ℂ) u a, ‖ψ ((q u).coeff a)‖ ≤ Real.exp Hq) →
        (discCutoff bits deg J radius rad (2*P) : ℝ) ≤ P*R^d₀ ∧
        (∀ u, ((q u).totalDegree : ℝ) ≤ P*R^d₀) ∧
        ∀ (ψ : F →+* ℂ) u, simplexMass (MvPolynomial.map ψ (q u)) ≤ (2:ℝ)^(P*R^d₀)) ∧
    let R := smoothR (m j)
    let N := m j ^ k
    let P := precision α (m j) (aux j)
    let Wmax := (2:ℝ)^((m j:ℝ)*R^((d₀+10:ℕ):ℝ))
    let side := ⌊(m j:ℝ)*(aux j:ℝ)^(2*α)*R^C₀⌋₊
    let β := Fin ⌈Q484.Scales.X (m j)^3⌉₊
    0 < N ∧ ∀ [NeZero N] [Nonempty β],
    letI : NumberField (D j) := towerNumberField K (D j)
    ∃ bad : Finset (FullGrid (Fin n) N),
    bad.card * ⌊R⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin n) N) ∧
    N • Q j = restrictPoints E.total (fieldPointArrow K (D j)) R₀ ∧
    ∃ (hinj : Function.Injective (label j))
      (ho : ∀ y : fieldRows E.total (D j), N • y = 0 → ∃ x, label j x = y)
      (hfix : ∀ σ : D j ≃ₐ[K] D j, σ • (N • Q j) = N • Q j),
      let τ := (conjugateEmbedding K (D j) Ω 1).toRingHom
      let ψ := fun σ => (conjugateEmbedding K (D j) Ω σ).toRingHom
      ∃ ζ : D j, IsPrimitiveRoot ζ N ∧ τ ζ = Complex.exp (2 * Real.pi * Complex.I / N) ∧
      let G := Multiplicative (FullGrid (Fin n) N)
      ∃ χ₀ : G → G →* (D j)ˣ, Function.Injective χ₀ ∧ (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) ∧
    (∀ (hq : Function.Bijective (fun x => (shiftQ (flattenShift n) N x).toAdd))
        (u : Fin l → ℤ) (y : G),
      τ (globalShiftChar χ₀ (fun x => (shiftQ (flattenShift n) N x).toAdd) hq
        (fun j => (u j : ZMod N)) y : D j) = Complex.exp (2 * Real.pi * Complex.I *
          (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) u)
            (shiftFreq (shiftBaseFreq (flattenShift n)) u) y.toAdd).val / N)) ∧
      ∀ {I : Type} [Fintype I] {r m₁ : ℕ} (idx : Fin r ≃ Fin k × β × Fin l)
        (coord : Fin m₁ ≃ ↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin l))ᶜ)) (Fin k → β)) × (Fin k → Letter (Fin n)))
        (active : I → Fin m₁) (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N)), 0 < m₁ →
        let slot := fun a => activeEmbedding idx (targetGridKey (targetWord k h) coord (active a))
        let M := ⌈precision 0 (m j) (aux j) * R ^ ((d₀+1:ℕ):ℝ)⌉₊
        let J := m j * ⌈R⌉₊^(k+65)
        let Ξ := I × ((Fin k → ℤ) ⊕ Finset (Fin k))
        let b := towerShift slot (m j)
        let Λ := Ξ × (Fin k × β)
        let freq := fun (w : Λ) (i : Fin l) => -b w.1 (idx.symm (w.2.1,w.2.2,i))
        let Y := JetIndex l J × FullGrid (Fin n) N
        let order := globalJetOrder (FullGrid (Fin n) N) l J
        ∃ raw : Λ → Matrix Y Y (D j),
        (∀ w v, freq w = freq v → raw w = raw v) ∧
        (∀ w, polynomialRowBits C params good (Q j) (label j) (h.symm (.inl ())) (shiftBlock h)
          order M (((n+1)*(D₀+d+2)+2)*(M+1)*(Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) + w₀ * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1) D₀ d Q₀ im ‖shiftDelta (shiftBasisDelta h period t mark) (freq w)‖ (raw w)) ∧
        registerCorrectionJet (m₀ := m j) (k := k) (label j) hinj ho (Q j) hfix period t mark p place
          d₀ g cc (aux j) (fun _ => D₁) idx coord active S τ ζ side P Wmax ψ raw

theorem jetInterpolation [IsAlgClosed Ω] (im : K) (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (α : ℝ)
    (hscale : PaperScale m aux) (hk : 2 ≤ k)
    (hα : 0 < α)
    (roots : ∀ᶠ j in atTop, ∀ z : Ω, z ^ (m j ^ k) = 1 → z ∈ D j)
    (hexp : complexExponential E exp) (him : im^2 = -1)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (hΔ : SectionDirectionsL (E := E) C params good Δ)
    (height c b₁ e₁ : ℕ) (B H₀ G₁ radius rad Hw : ℝ) (hr : 0 < rad) (hr1 : rad ≤ 1)
    (wit : registerWitnessBits (k := k) (m := m) (D := D) (Q := Q) (label := label) E C im p place R₀ params good period exp mark aux α) :
    JetInterpolation (k := k) (m := m) (D := D) (Q := Q) (label := label)
      E C im p place R₀ params good period mark aux α Δ height c b₁ e₁ B H₀ G₁ radius rad Hw := by
  obtain ⟨D₁,hDM,cc,d₀,D₀,d,w₀,Q₀,hd,hQ₀,run⟩ :=
    canonicalRows E C im p place R₀ params good period exp mark aux α hscale hk hα roots wit
  unfold JetInterpolation
  intro t g l h
  refine ⟨D₁,hDM,cc,d₀,D₀,d,w₀,Q₀,hd,hQ₀,everySample E C aux α d₀ hscale hk hα,?_⟩
  intro a expo
  have hrange := interpolation C params good period mark hexp Δ hΔ p place d₀ g cc hscale hk
    height c b₁ e₁ a α expo B H₀ G₁ radius rad Hw D₀ d w₀ Q₀ hα le_rfl hr hr1 hd hQ₀ le_rfl
  filter_upwards [run] with b hb
  intro T hT s C₀ hC₀
  have hA : 0 ≤ ((↑(n+1:ℕ):ℝ)*(3+Real.log Q₀)+2) := by
    have hq := Real.log_nonneg hQ₀
    positivity
  filter_upwards [hb T hT C₀ hC₀,hrange,
    tower_candidate (V := Unit ⊕ (Option (Fin n) × ρ)) hscale hα k d₀
      ((n+1)*(D₀+d+2)+2) w₀ 1 hd _ radius rad hA hr hr1] with j rows stage masses
  refine ⟨stage,him,?_,?_⟩
  · intro R P M J deg bits Hq F U _ _ q hdeg hq
    obtain ⟨_,_,_,_,mass⟩ := masses ((m j:ℝ)*R) (by rw [pow_one])
    obtain ⟨hc,hd',hm⟩ := mass (K := ℚ) q hdeg hq
    exact ⟨hc,hd',fun ψ u => hm ψ.toRatAlgHom u⟩
  intro R N P Wmax side β
  obtain ⟨hn,rows⟩ := rows
  refine ⟨hn,?_⟩
  intro nz ne
  letI : NumberField (D j) := towerNumberField K (D j)
  obtain ⟨bad,hbad,hQ,hinj,ho,hfix,ζ,hζ,hτ,letters⟩ := rows
  refine ⟨bad,hbad,hQ,hinj,ho,hfix,?_⟩
  intro τ ψ
  refine ⟨ζ,hζ,hτ,?_⟩
  intro G
  obtain ⟨χ₀,hχ,hmul,hpair⟩ := Q484.NodeVary.jetPairing n τ ζ hζ.pow_eq_one hτ
  refine ⟨χ₀,hχ,hmul,hpair,?_⟩
  intro I inst r m₁ idx coord active S hm₁
  exact letters idx coord active S hm₁

#print axioms jetInterpolation
end Q484.ChartPhysical
