import Q484.ChartPhysical.SignedBoxGrid
import Q484.ChartPhysical.SignedApplied
import Q484.ChartPhysical.SignedRaw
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
open NumberField
def AppliedGrid {n : ℕ} {σ : Type} [Fintype σ]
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

      let s := ((d₀+6:ℕ):ℝ) + 1
      let bits := ⌈prec * R ^ (s + T + (k : ℝ) + 70)⌉₊
      let L := ⌈prec * R ^ (s + T + (k : ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
      0 < N ∧ 0 < eta ∧ rho ≤ eta ∧ ∀ [NeZero N],
      ∃ (bad : Finset (FullGrid (Fin n) N)) (S : Set (Fin l → ℝ)),
        bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n) N) ∧
        (∀ x ∉ bad, 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N x)) Sᶜ) ∧
        0 < L ∧ 0 < ⌊R⌋₊ ∧ L * ⌊R⌋₊ ^ 40 ≤ N ∧ L ≤ m ^ 2 ∧
        ∀ {F : Type} [Field F] [NumberField F] [Algebra K F]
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
          let X := JetIndex l J × G
          let I := JetIndex l J × (Fin l → Fin N)
          let raw : Matrix X X (MvPolynomial (Fin n) F) :=
            shiftedJet (jetIndices l J) (globalJetOrder (FullGrid (Fin n) N) l J) 1
              (fun x j => zeroSpecialize (a x j))
          ∀ (π : Equiv.Perm X) (corr lift : Matrix X X F) (c c₀ bad₀ : ℕ),
            lift.rank ≤ bad₀ + (1-corr).rank →
            (1-corr).rank * ⌊R^31⌋₊ ≤ 2*c*Fintype.card X →
            bad₀ * ⌊R^31⌋₊ ≤ Fintype.card X*(1+c₀) →
            ∀ S : ℝ, 0 ≤ S →
            let P := prec
            let u := Real.exp (3*J*W)
            let v := Real.exp (J*W)
            let B := (m:ℝ)^a₀
            let W := (2:ℝ)^(prec*R^((d₀+8:ℕ):ℝ))
    let shift := waveShear π raw * (waveShear π corr).map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) +
      lift.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
    (∀ i j, ((shift i j).totalDegree:ℝ) ≤ S) →
    (∀ (τ : InfinitePlace F) i j a, ‖τ.embedding ((shift i j).coeff a)‖ ≤ Real.exp S) →
    let A := ((shift.submatrix π.symm π.symm).map (eval (fun i => (z i : F)))).map ψ.toRingHom
    let size := (Fintype.card X:ℝ)
    let norm := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I)
    ∃ (E : Matrix X X ℂ) (D M : Matrix I I ℂ),
      U * (A-E) * V = D + M ∧
      (∀ x y, frequencyBox L ⌊R⌋₊ x ≠ frequencyBox L ⌊R⌋₊ y → D x y = 0) ∧
      M.rank * ⌊R⌋₊^31 ≤ (2*l+4*c+c₀+2)*Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) E‖ ≤ (2:ℝ)^(-P*R^T) ∧
      ‖norm D‖ ≤ W ∧
      ‖norm M‖ ≤ size * (size^2 * (u * ((S+1)^n * Real.exp S * B^S + (1/2:ℝ)^bits) * v)) + W

theorem appliedGrid {n : ℕ} {σ : Type} [Fintype σ]
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (m D power : ℕ) (α : ℝ) (d₀ k a₀ d : ℕ) (B : ℝ) (e₁ e₂ b : ℕ) (T : ℝ)
    (hm : 1 ≤ m) (paper : Bool := false)
    (grid : SignedBoxGrid exp e t C m D power α d₀ k a₀ d B e₁ e₂ b T paper)
    (budget :
      let N := m^power
      let R := smoothR m
      let l := Fintype.card (Fin 1 × Letter (Fin n))
      let J := sectionOrder paper m k
      let P := precision α m D
      let H := ⌈P * R ^ ((d₀+6:ℕ):ℝ)⌉₊
      let s := ((d₀+6:ℕ):ℝ) + 1
      let bits := ⌈P * R ^ (s + T + (k:ℝ) + 70)⌉₊
      ∀ [NeZero N],
      (Fintype.card (JetIndex l J × Multiplicative (FullGrid (Fin n) N)) : ℝ) *
        (1/2:ℝ)^bits ≤ (2:ℝ)^(-P*R^T) ∧
      (2*(m:ℝ)^2 + 1)^l * 2^H ≤ (2:ℝ)^(P*R^((d₀+8:ℕ):ℝ))) :
    AppliedGrid exp e t C m D power α d₀ k a₀ d B e₁ e₂ b T paper := by
  unfold AppliedGrid
  intro l R N eta rho prec s bits L
  obtain ⟨hn,he,hr,hg⟩ := grid
  refine ⟨hn,he,hr,?_⟩
  intro nz
  obtain ⟨bad,S,hcard,hsep,hL,hR,hgrid,hsq,run⟩ := hg
  refine ⟨bad,S,hcard,hsep,hL,hR,hgrid,hsq,?_⟩
  intro F _ _ _ label ψ hinj
  obtain ⟨p,hp,hz⟩ := run label ψ hinj
  refine ⟨p,hp,?_⟩
  intro z hsize u y mat v
  obtain ⟨hu,hinv,hM,hI,hv,U,hUV,hVU,hU,hV,go⟩ := hz z hsize
  refine ⟨hu,hinv,hM,hI,hv,U,hUV,hVU,hU,hV,?_⟩
  intro Δ hΔ P hP q cut M Q hp₁ hp₂ hq₁ hq₂ hcut hQ hM' a X I raw π corr lift c c₀ bad₀ hl hc hb S₀ hS
  let J := sectionOrder paper m k
  have hraw := go Δ hΔ P hP q cut hp₁ hp₂ hq₁ hq₂ hcut hQ hM'
  have ht : bad.card * (jetIndices l J).card * ⌊R⌋₊^40 ≤ Fintype.card X := by
    unfold X
    rw [Fintype.card_prod,mul_comm bad.card, Nat.mul_assoc, jetIndices_card_eq]
    apply Nat.mul_le_mul_left
    exact hcard.trans_eq (Fintype.card_congr (Multiplicative.ofAdd : FullGrid (Fin n) N ≃ Multiplicative (FullGrid (Fin n) N)))
  obtain ⟨heps,hmain⟩ := budget
  have hR' : 1 ≤ R := Nat.floor_pos.mp hR
  have hB : 1 ≤ (m:ℝ)^a₀ := one_le_pow₀ (by exact_mod_cast hm)
  apply signedApplied U _ hUV hVU ψ.toRingHom z raw hR' ht _ π corr lift hl hc hb hS hB hsize heps hmain
  unfold raw
  rw [signedRaw]
  exact hraw

#print axioms appliedGrid
end Q484.ChartPhysical




