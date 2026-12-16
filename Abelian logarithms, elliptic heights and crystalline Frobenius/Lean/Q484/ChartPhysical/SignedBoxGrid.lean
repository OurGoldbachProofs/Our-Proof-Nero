import Q484.ChartPhysical.Order
import Q484.ChartPhysical.SignedHeight
import Q484.ChartPhysical.SignedCorrected
import Q484.ChartPhysical.SignedBasis
import Q484.ChartPhysical.SignedPairing
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.ChartPhysical
open Q484.FourierCut Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase Q484.Scales
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
variable {Idx : Type} [Fintype Idx]

open Q484.Smooth Q484.Local Q484.PositiveSection MvPolynomial
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 12000000
open Q484.Stopping
noncomputable def frameLog (l N J : ℕ) (b : ℝ) :=
  Real.log (max 1 (max (1 + l * (b * (N + (N:ℝ) * J)))
    (max ((J:ℝ) + l + 1 + J) ((l:ℝ)*b+b+1))))

def SignedBoxGrid {n : ℕ} {σ : Type} [Fintype σ]
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (m D power : ℕ) (α : ℝ) (d₀ k a₀ d : ℕ) (B : ℝ) (e₁ e₂ b : ℕ) (T : ℝ) (paper : Bool := false) : Prop :=
      let l := Fintype.card (Fin 1 × Letter (Fin n))
      let R := smoothR m
      let N := m ^ power
      let eta := 8 * (R ^ b)⁻¹
      let rho := (R ^ ((b : ℝ) + 1))⁻¹
      let prec :=  precision α m D
      let H := ⌈prec * R ^ ((d₀+6:ℕ):ℝ)⌉₊
      let s := ((d₀+6:ℕ):ℝ) + 1
      let bits := ⌈prec * R ^ (s + T + (k : ℝ) + 70)⌉₊
      let L := ⌈prec * R ^ (s + T + (k : ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
      0 < N ∧ 0 < eta ∧ rho ≤ eta ∧ ∀ [NeZero N],
      ∃ (bad : Finset (FullGrid (Fin n) N)) (S : Set (Fin l → ℝ)),
        bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n) N) ∧
        (∀ x ∉ bad, 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N x)) Sᶜ) ∧
        0 < L ∧ 0 < ⌊R⌋₊ ∧ L * ⌊R⌋₊ ^ 40 ≤ N ∧ L ≤ m ^ 2 ∧
        ∀ {F : Type} [Field F] [Algebra K F]
          (label : (Fin n → ZMod N) →+ fieldRows E.total F)
          (ψ : F →ₐ[K] ℂ), Function.Injective label →
          ∃ p : ((Fin n → ZMod N) ≃ₗ[ℤ] (Fin n → ZMod N)),
          (∀ v, archPoints E ψ (label v) =
            periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N (p v)) ∧
          ∀ z : Fin n → ℤ, (∀ i, |(z i : ℝ)| ≤ (m:ℝ)^a₀) →
          let u := fun i => (z i : F)
          let y := fun i => (z i : ℂ)
          let mat := shiftBasisMatrix (flattenShift n) e t (t.symm y)
          let v := symbolDirections mat
          ψ.toRingHom ∘ u = y ∧ mat⁻¹ * mat = 1 ∧
          (∀ i j, ‖mat i j‖ ≤ (m:ℝ)^e₂) ∧ (∀ i j, ‖mat⁻¹ i j‖ ≤ (m:ℝ)^e₂) ∧
          (∀ i, (∑ r, ‖v i r‖) * (2 * Real.pi) ≤ (m : ℝ)^e₁) ∧
          let J := sectionOrder paper m k
          let G := Multiplicative (FullGrid (Fin n) N)
          let point := fun g : G => Q484.FourierCut.gridPoint (flattenOne n N (nodeCenterPerm p.toEquiv g.toAdd))
          let V : Matrix (JetIndex l J × G) (JetIndex l J × (Fin l → Fin N)) ℂ := signedColumns J point v (frequency (N := N) (fun i : JetIndex l J => i.val))
          let W := frameLog l N J (max 1 ((m:ℝ)^e₂))
          ∃ U : Matrix (JetIndex l J × (Fin l → Fin N)) (JetIndex l J × G) ℂ,
          U * V = 1 ∧ V * U = 1 ∧
          (∀ i j, ‖U i j‖ ≤ Real.exp (3*J*W)) ∧ (∀ i j, ‖V i j‖ ≤ Real.exp (J*W)) ∧
          ∀ (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)),
          (∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
            ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
              sectionValue C.U (Δ i s) y.toMul.left hy) →
          ∀ (P : Fin n → σ → MvPolynomial σ K),
          (letI := (sectionConstants C).toAlgebra
           ∀ i j, aeval C.coord (P i j) = Δ i (C.coord j)) →
          ∀ (q : MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) F) (cut : ℕ),
          ∀ {M : ℝ} {Q : ℕ},
          (∀ i j, simplexMass (MvPolynomial.map ψ.toRingHom (nodeField P i j)) ≤ B) →
          (∀ i j, (nodeField (F := F) P i j).totalDegree ≤ d) →
          simplexMass (MvPolynomial.map ψ.toRingHom q) ≤ M → q.totalDegree ≤ Q →
          (cut : ℝ) ≤ prec * R^d₀ → (Q : ℝ) ≤ prec * R^d₀ → M ≤ (2:ℝ)^(prec * R^d₀) →
          let a := discLetter (flattenShift n) C label ((flattenShift n).symm (.inl ()))
            (Readout.shiftBlock (flattenShift n)) Δ q cut J
          let order := fun x : JetIndex l J × G => (x.2.toAdd, (globalJetOrder G l J x).2)
          let raw := ((polyGridJet (jetIndices l J) a).map zeroSpecialize).submatrix order order
          ∀ (corr lift : Matrix (JetIndex l J × G) (JetIndex l J × G) F),
          let A := ((raw * corr.map MvPolynomial.C + lift.map MvPolynomial.C).map (eval u)).map ψ.toRingHom
          ∀ a₀ : ℝ, 0 ≤ a₀ → (∀ i j, ‖A i j‖ ≤ a₀) →
            BoxOutput m L H bits ⌊R⌋₊ ((1-corr).rank + lift.rank + bad.card * (jetIndices l J).card)
              a₀ (Real.exp (3*J*W)) (Real.exp (J*W)) A U V

theorem signedBoxGrid {n : ℕ} {σ : Type} [Fintype σ]
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (m D power : ℕ) (α : ℝ) (d₀ k a₀ d : ℕ) (B : ℝ) (e₁ e₂ b : ℕ) (T : ℝ)
    (grid : SignedGrid exp e t C m D power α d₀ k a₀ d B e₁ e₂ b T) (paper : Bool := false) :
    SignedBoxGrid exp e t C m D power α d₀ k a₀ d B e₁ e₂ b T paper := by
  unfold SignedBoxGrid
  intro l R N eta rho prec H s bits L
  obtain ⟨hn,he,hr,hg⟩ := grid
  refine ⟨hn,he,hr,?_⟩
  intro nz
  obtain ⟨bad,S,hcard,hsep,hL,hR,hgrid,hsq,run⟩ := hg
  refine ⟨bad,S,hcard,hsep,hL,hR,hgrid,hsq,?_⟩
  intro F _ _ label ψ hinj
  obtain ⟨p,hp,hz⟩ := run label ψ hinj
  refine ⟨p,hp,?_⟩
  intro z hsize u y mat v
  obtain ⟨hu,hinv,hM,hI,hv,go⟩ := hz z hsize
  refine ⟨hu,hinv,hM,hI,hv,?_⟩
  intro J G point V W
  obtain ⟨χ,q₀,hχ,hphase⟩ := signedPairing p.toEquiv (fun x y => map_add p x y)
  let B' := max 1 ((m:ℝ)^e₂)
  have hW : 0 ≤ W := Real.log_nonneg (le_max_left _ _)
  have hmaj : max (1 + l * (B' * (N + (N:ℝ) * J)))
      (max ((J:ℝ) + l + 1 + J) ((l:ℝ)*B'+B'+1)) ≤ Real.exp W := by
    unfold W frameLog
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
    exact le_max_right _ _
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hmaj
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp h₂
  obtain ⟨U,hUV,hVU,hU,hV⟩ := signedBasis J point χ q₀ hχ hphase mat mat⁻¹ hinv
    (le_max_left 1 ((m:ℝ)^e₂)) (fun i j => (hM i j).trans (le_max_right _ _))
    (fun i j => (hI i j).trans (le_max_right _ _)) hW h₁ h₂ h₃


  refine ⟨U,hUV,?_,hU,hV,?_⟩
  · refine hVU.trans ?_
    ext i j
    by_cases he : i = j <;> simp [Matrix.one_apply,he]
  intro Δ hΔ P hP q cut M Q hp₁ hp₂ hq₁ hq₂ hcut hQ hM' a order raw corr lift A bound hb hA
  obtain ⟨f,coeff,heq,hjets,hgood⟩ := go Δ hΔ P hP q cut J (sectionOrder_le paper m k) hp₁ hp₂ hq₁ hq₂ hcut hQ hM'
  have approx := signedFourier ψ.toRingHom m L H bits J ((m:ℝ)^e₁) p.toEquiv bad v
    (raw.map (eval u)) (by positivity) hv hsq hsep heq hjets hgood
  exact signedCorrected ψ.toRingHom _ _ _ _ hL hR hgrid hsq u raw corr lift approx
    U hUV hb (Real.exp_pos _).le (Real.exp_pos _).le hA hU hV

#print axioms signedBoxGrid
end Q484.ChartPhysical



