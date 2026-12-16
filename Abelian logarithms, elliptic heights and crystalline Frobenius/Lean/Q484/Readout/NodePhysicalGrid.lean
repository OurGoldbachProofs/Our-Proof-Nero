import Q484.Readout.NodePresentedGrid
import Q484.Readout.NodeInput
import Q484.Readout.NodeGridResolve
import Q484.FourierCut.NodeMatrixBounds
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.Readout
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
theorem nodePhysicalGrid
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n : ℕ} {σ : Type} [Fintype σ]
    : ∀ (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (f : A.variety.left ⟶ space Idx K) (i : Idx) (hi : f ⁻¹ᵁ U K i ≠ ⊥)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    {m D : ℕ → ℕ} (h : PaperScale m D) {power : ℕ} (hp : 2 ≤ power)
    {α : ℝ} (hα : 0 ≤ α) (d₀ k a₀ d e₀ : ℕ) (poly : MvPolynomial (Fin n) ℚ) (anchor : Fin n → ℤ)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) {B : ℝ} (hB : 0 ≤ B),
    let l := Fintype.card (Fin 1 × Letter (Fin n))
    ∃ e₁ e₂ : ℕ, 0 < e₁ ∧ ∀ᶠ b : ℕ in atTop, ∀ T : ℝ, 0 ≤ T → ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let N := m j ^ power
      let eta := 8 * (R ^ b)⁻¹
      let rho := (R ^ ((b : ℝ) + 1))⁻¹
      let prec :=  precision α (m j) (D j)
      let H := ⌈prec * R ^ ((d₀+6:ℕ):ℝ)⌉₊
      let s := ((d₀+6:ℕ):ℝ) + 1
      let bits := ⌈prec * R ^ (s + T + (k : ℝ) + 70)⌉₊
      let L := ⌈prec * R ^ (s + T + (k : ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
      0 < N ∧ 0 < eta ∧ rho ≤ eta ∧ ∀ [NeZero N],
      ∃ (bad : Finset (FullGrid (Fin n) N)) (S : Set (Fin l → ℝ)),
        bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n) N) ∧
        (∀ x ∉ bad, 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N x)) Sᶜ) ∧
        0 < L ∧ 0 < ⌊R⌋₊ ∧ L * ⌊R⌋₊ ^ 40 ≤ N ∧ L ≤ m j ^ 2 ∧
        ∀ {F : Type} [Field F] [Algebra K F]
          (label : (Fin n → ZMod N) →+ fieldRows E.total F)
          (ψ : F →ₐ[K] ℂ), Function.Injective label →
          ∃ p : ((Fin n → ZMod N) ≃ₗ[ℤ] (Fin n → ZMod N)),
          (∀ v, archPoints E ψ (label v) =
            periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N (p v)) ∧
          ∀ {w : ℕ} (A₀ : Matrix (Fin k → Letter (Fin n)) (Fin w) ℤ),
          (∀ size : ℕ, size ≤ m j ^ a₀ → ∀ x : Option (Fin n → Fin size), ∃ c : Fin w → ℂ,
            ‖Q484.Criterion.gridJet k (2*Real.pi*Complex.I) (scaledPeriod e t (2*Real.pi*Complex.I)) poly anchor x -
              (fun g => ∑ r, (A₀ g r : ℂ) * c r)‖ ≤ ((2:ℝ)^(m j^4))⁻¹ ∧
              ∀ r, ‖c r‖ ≤ (m j:ℝ)^e₀) →
          ∀ size : ℕ, size ≤ m j ^ a₀ → ∀ x : Option (Fin n → Fin size),
          let u := nodeInput F anchor x
          let y := Q484.Criterion.gridPoint anchor x
          let mat := shiftBasisMatrix (flattenShift n) e t (t.symm y)
          let dir := nodeDirection (flattenShift n) k poly anchor y
          let v := symbolDirections mat
          ψ.toRingHom ∘ u = y ∧
          (∀ g, ‖dir g‖ ≤ (m j:ℝ)^e₂) ∧ mat⁻¹ * mat = 1 ∧
          (∀ i j', ‖mat i j'‖ ≤ (m j:ℝ)^e₂) ∧ (∀ i j', ‖mat⁻¹ i j'‖ ≤ (m j:ℝ)^e₂) ∧
          (∃ c : Fin w → ℂ, (∀ r, ‖c r‖ ≤ (2:ℝ)^(m j^2)) ∧
            ∀ g, ‖globalFullTransform (fun _ : Fin k => mat) dir g -
              ∑ r, (A₀ (targetWord k (flattenShift n) g) r : ℂ) * c r‖ ≤ ((2:ℝ)^(m j^4))⁻¹) ∧
          (∀ i, (∑ r, ‖v i r‖) * (2 * Real.pi) ≤ (m j : ℝ)^e₁) ∧
          ∀ (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)),
          (∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
            ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
              sectionValue C.U (Δ i s) y.toMul.left hy) →
          ∀ (P : Fin n → σ → MvPolynomial σ K),
          (letI := (sectionConstants C).toAlgebra
           ∀ i j, aeval C.coord (P i j) = Δ i (C.coord j)) →
          ∀ (q : MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) F) (cut J : ℕ),
          J ≤ m j * ⌈R⌉₊ ^ (k+65) →
          ∀ {M : ℝ} {Q : ℕ},
          (∀ i j, simplexMass (MvPolynomial.map ψ.toRingHom (nodeField P i j)) ≤ B) →
          (∀ i j, (nodeField (F := F) P i j).totalDegree ≤ d) →
          simplexMass (MvPolynomial.map ψ.toRingHom q) ≤ M → q.totalDegree ≤ Q →
          (cut : ℝ) ≤ prec * R^d₀ → (Q : ℝ) ≤ prec * R^d₀ → M ≤ (2:ℝ)^(prec * R^d₀) →
          let G := Multiplicative (FullGrid (Fin n) N)
          let a := discLetter (flattenShift n) C label ((flattenShift n).symm (.inl ()))
            (Readout.shiftBlock (flattenShift n)) Δ q cut J
          let order := fun x : JetIndex l J × G => (x.2.toAdd, (globalJetOrder G l J x).2)
          let Z := (((polyGridJet (jetIndices l J) a).map zeroSpecialize).map (eval u)).submatrix order order
          ∃ (f : (Fin l → ℂ) → ℂ) (coeff : G → (Fin l → ℕ) → F),
            Z = shiftedJet (jetIndices l J) (globalJetOrder G l J) 1 coeff ∧
            retainedJets S eta L H bits J v f ∧
            ∀ g : G, nodeCenterPerm p.toEquiv g.toAdd ∉ bad → ∀ i : Fin l → ℕ, (∑ j, i j) ≤ J →
              ψ (coeff g i) = holoMultiDeriv v i f
                (fun j => (Q484.FourierCut.gridPoint (flattenOne n N (nodeCenterPerm p.toEquiv g.toAdd)) j : ℂ)) /
                  ∏ j, ((i j).factorial : ℂ) := by
  intro e t f i hi base C hC m D h power hp α hα d₀ k a₀ d e₀ poly anchor ker B hB l
  obtain ⟨e₁,he₁,hgrid⟩ := nodePresentedGrid hexp hs e t f i hi C hC h hp hα d₀ k (a₀+1) d hB
  obtain ⟨eM,_,hmat⟩ := node_matrix_bounds e t (a₀+1)
  obtain ⟨ed,hdir⟩ := nodeDirectionBound (flattenShift n) k poly anchor a₀
  refine ⟨e₁,max ed eM,he₁,?_⟩
  filter_upwards [hgrid] with b hb
  intro T hT
  filter_upwards [hb T hT, h.m_top.eventually hmat, h.m_top.eventually hdir,
    h.m_top.eventually (nodeInput_bound anchor a₀), h.m_top.eventually (eventually_ge_atTop 1),
    nodeGridNumerics h (show (0:ℝ) < 1 by norm_num) e₀] with j hj hm hd hu hj1 hc
  intro R N eta rho prec H s bits L
  obtain ⟨hn,he,hr,hg⟩ := hj
  refine ⟨hn,he,hr,?_⟩
  intro inst
  obtain ⟨bad,S,hcard,hsep,hL,hR,hgrid',hsq,hrun⟩ := hg
  refine ⟨bad,S,hcard,hsep,hL,hR,hgrid',hsq,?_⟩
  intro F _ _ label ψ hinj
  obtain ⟨p,hp'⟩ := nodeCenters_relabel E ψ e exp t label hs ker hinj
  refine ⟨p,hp',?_⟩
  intro w A₀ ha size hsize x u y mat dir v
  have hy := hu size hsize x
  have hmap : ψ ∘ u = y := nodeInput_map ψ.toRingHom anchor x
  have hstep := hrun label ψ p.toEquiv hp' u (fun r => by
    change ‖(ψ ∘ u) r‖ ≤ _
    rw [hmap]
    exact (norm_le_pi_norm y r).trans hy)
  rw [hmap] at hstep
  obtain ⟨hinv,hM,hI,_⟩ := hm y hy
  have h1 : (1:ℝ) ≤ m j := by exact_mod_cast hj1
  refine ⟨hmap,fun g => (hd size hsize x g).trans (pow_le_pow_right₀ h1 (le_max_left _ _)),
    hinv,fun r q => (hM r q).trans (pow_le_pow_right₀ h1 (le_max_right _ _)),
    fun r q => (hI r q).trans (pow_le_pow_right₀ h1 (le_max_right _ _)),?_,hstep⟩
  obtain ⟨c,hc',happ⟩ := nodeGridApprox (flattenShift n) e t k poly anchor A₀ ha size hsize x
  exact ⟨c,fun r => (hc' r).trans hc.1,happ⟩

end Q484.Readout


