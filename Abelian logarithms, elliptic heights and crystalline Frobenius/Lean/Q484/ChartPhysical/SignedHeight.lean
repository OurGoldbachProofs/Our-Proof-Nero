import Q484.Readout.NodePresentedGrid
import Q484.Readout.NodeInput
import Q484.Readout.NodeGridResolve
import Q484.FourierCut.NodeMatrixBounds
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
def SignedGrid {n : ℕ} {σ : Type} [Fintype σ]
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (m D power : ℕ) (α : ℝ) (d₀ k a₀ d : ℕ) (B : ℝ) (e₁ e₂ b : ℕ) (T : ℝ) : Prop :=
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
          ∀ (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)),
          (∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
            ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
              sectionValue C.U (Δ i s) y.toMul.left hy) →
          ∀ (P : Fin n → σ → MvPolynomial σ K),
          (letI := (sectionConstants C).toAlgebra
           ∀ i j, aeval C.coord (P i j) = Δ i (C.coord j)) →
          ∀ (q : MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) F) (cut J : ℕ),
          J ≤ m * ⌈R⌉₊ ^ (k+65) →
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
                  ∏ j, ((i j).factorial : ℂ)

theorem signedGrid
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n : ℕ} {σ : Type} [Fintype σ]
    : ∀ (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (f : A.variety.left ⟶ space Idx K) (i : Idx) (hi : f ⁻¹ᵁ U K i ≠ ⊥)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    {m D : ℕ → ℕ} (h : PaperScale m D) {power : ℕ} (hp : 2 ≤ power)
    {α : ℝ} (hα : 0 ≤ α) (d₀ k a₀ d : ℕ)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) {B : ℝ} (hB : 0 ≤ B),
    ∃ e₁ e₂ : ℕ, 0 < e₁ ∧ ∀ᶠ b : ℕ in atTop, ∀ T : ℝ, 0 ≤ T → ∀ᶠ j in atTop,
      SignedGrid exp e t C (m j) (D j) power α d₀ k a₀ d B e₁ e₂ b T := by
  intro e t f i hi base C hC m D h power hp α hα d₀ k a₀ d ker B hB
  obtain ⟨e₁,he₁,hgrid⟩ := nodePresentedGrid hexp hs e t f i hi C hC h hp hα d₀ k a₀ d hB
  obtain ⟨e₂,_,hmat⟩ := node_matrix_bounds e t a₀
  refine ⟨e₁,e₂,he₁,?_⟩
  filter_upwards [hgrid] with b hb
  intro T hT
  filter_upwards [hb T hT, h.m_top.eventually hmat] with j hj hm
  unfold SignedGrid
  intro l R N eta rho prec H s bits L
  obtain ⟨hn,he,hr,hg⟩ := hj
  refine ⟨hn,he,hr,?_⟩
  intro inst
  obtain ⟨bad,S,hcard,hsep,hL,hR,hgrid',hsq,hrun⟩ := hg
  refine ⟨bad,S,hcard,hsep,hL,hR,hgrid',hsq,?_⟩
  intro F _ _ label ψ hinj
  obtain ⟨p,hp'⟩ := nodeCenters_relabel E ψ e exp t label hs ker hinj
  refine ⟨p,hp',?_⟩
  intro z hz u y mat v
  have hmap : ψ ∘ u = y := by
    funext i
    simp [u,y]
  have hy : ‖y‖ ≤ (m j:ℝ)^a₀ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    simpa only [y,Complex.norm_intCast] using hz i
  have hstep := hrun label ψ p.toEquiv hp' u (fun r => by
    change ‖(ψ ∘ u) r‖ ≤ _
    rw [hmap]
    exact (norm_le_pi_norm y r).trans hy)
  rw [hmap] at hstep
  obtain ⟨hinv,hM,hI,_⟩ := hm y hy
  exact ⟨hmap,hinv,hM,hI,hstep⟩

end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.signedGrid

