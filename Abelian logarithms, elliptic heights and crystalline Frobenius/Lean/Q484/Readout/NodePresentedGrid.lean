import Q484.Readout.NodeMassScale
import Q484.Readout.NodePresentedField
import Q484.Readout.NodeGridKeep
import Q484.Readout.NodeCenters
import Q484.FourierCut.NodeDirectionBound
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
theorem nodePresentedGrid
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n : ℕ} {σ : Type} [Fintype σ]
    : ∀ (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (f : A.variety.left ⟶ space Idx K) (i : Idx) (hi : f ⁻¹ᵁ U K i ≠ ⊥)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    {m D : ℕ → ℕ} (h : PaperScale m D) {power : ℕ} (hp : 2 ≤ power)
    {α : ℝ} (hα : 0 ≤ α) (d₀ k a₀ d : ℕ) {B : ℝ} (hB : 0 ≤ B),
    let l := Fintype.card (Fin 1 × Letter (Fin n))
    ∃ e₁ : ℕ, 0 < e₁ ∧ ∀ᶠ b : ℕ in atTop, ∀ T : ℝ, 0 ≤ T → ∀ᶠ j in atTop,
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
          (ψ : F →ₐ[K] ℂ) (p : Equiv.Perm (Fin n → ZMod N)),
          (∀ v, archPoints E ψ (label v) =
            periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N (p v)) →
          ∀ u : Fin n → F, (∀ i, ‖ψ (u i)‖ ≤ (m j : ℝ)^a₀) →
          let v := symbolDirections (shiftBasisMatrix (flattenShift n) e t (t.symm (ψ ∘ u)))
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
            ∀ g : G, nodeCenterPerm p g.toAdd ∉ bad → ∀ i : Fin l → ℕ, (∑ j, i j) ≤ J →
              ψ (coeff g i) = holoMultiDeriv v i f
                (fun j => (Q484.FourierCut.gridPoint (flattenOne n N (nodeCenterPerm p g.toAdd)) j : ℂ)) /
                  ∏ j, ((i j).factorial : ℂ) := by
  intro e t f i hi base C hC m D h power hp α hα d₀ k a₀ d B hB l
  obtain ⟨e₁,he₁,hv⟩ := node_direction_bound e t a₀
  refine ⟨e₁,he₁,?_⟩
  filter_upwards [nodeGridKeep hexp hs e t f i hi C hC h hp hα d₀ k e₁ he₁] with b hb
  intro T hT
  filter_upwards [hb T hT, h.m_top.eventually hv, h.m_top.eventually (eventually_ge_atTop 1),
    nodeMassScale h hα hB n (Fintype.card (Unit ⊕ (Option (Fin n) × σ))) d a₀ d₀]
    with j hj hvj hm hcost
  intro R N eta rho prec H s bits L
  obtain ⟨hn,he,hr,hg⟩ := hj
  refine ⟨hn,he,hr,?_⟩
  intro inst
  obtain ⟨bad,S,hcard,hsep,hkeep,hball,hL,hR,hgrid,hsq,hret⟩ := hg
  refine ⟨bad,S,hcard,hsep,hL,hR,hgrid,hsq,?_⟩
  intro F _ _ label ψ p hrel u hu v
  have hpos : 1 ≤ (m j : ℝ)^a₀ := one_le_pow₀ (by exact_mod_cast hm)
  have hdir := hvj (ψ ∘ u) ((pi_norm_le_iff_of_nonneg (zero_le_one.trans hpos)).mpr hu)
  refine ⟨hdir,?_⟩
  intro Δ hΔ P hP q cut J hJ M Q hM hD hq hQ hcut hdeg hsize
  have hmass := hcost cut Q M hcut hdeg ((simplexMass_nonneg _).trans hq) hsize
  rw [← Real.rpow_natCast R (d₀+6)] at hmass
  have hRpos : 0 < R := smoothR_pos _
  exact nodePresentedField exp e t C hexp Δ hΔ label ψ q P hP u cut J
    (nodeCenterPerm p) bad hkeep (fun _ => rfl) (nodeCenters_of_relabel E ψ e exp t label p hrel)
    he (show 0 ≤ rho by unfold rho; positivity) (one_le_pow₀ (by norm_num)) hball hsep
    (fun r τ J₁ hh => hret r τ J₁ (hh.trans hJ)) hB hM hD hq hQ hpos hu hmass hdir

end Q484.Readout


