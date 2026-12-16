import Q484.Readout.NodeTupleShift
import Q484.Readout.NodeJetCore
import Q484.Readout.NodeLetterGerm
import Q484.Readout.NodeComposition
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Topology
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Main Q484.FourierCut Q484.Tubes Q484.Smooth Q484.Local
open MvPolynomial
set_option maxHeartbeats 8500000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false

variable {K F : Type} [Field K] [Algebra K ℂ] [Field F] [Algebra K F]
    {V : AbelianVariety K} {E : VectorExtension V} {σ : Type} [Fintype σ] {n N : ℕ} [NeZero N]
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
local notation "D" => Fintype.card (Fin 1 × Letter (Fin n))
local notation "h₀" => (flattenShift n)
local notation "i₀" => (Equiv.symm (flattenShift n) (Sum.inl ()))
local notation "Σ₀" => Unit ⊕ (Option (Fin n) × σ)

def nodeTaylor (ψ : F →+* ℂ) (q : MvPolynomial Σ₀ F)
    (P : (Fin n → ℕ) → MvPolynomial Σ₀ F) : Prop :=
  ∀ (s : ℂ) (Y : Option (Fin n) → fieldRows E.total ℂ),
    (∀ a, (Y a).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U) →
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      let Z := fun v : Fin n → ℂ => Sum.elim (fun _ : Unit => s)
        (fun ji : Option (Fin n) × σ => sectionAt C (C.coord ji.2)
          (Y ji.1 + exp (t.symm (if ji.1 = none then v else 0))))
      HasSum (fun a => eval (Z 0) (MvPolynomial.map ψ (P a)) * ∏ i, w i ^ a i)
        (eval (Z w) (MvPolynomial.map ψ q))

theorem nodeGeometryJet (hexp : complexExponential E exp)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (hΔ : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (Δ i s) y.toMul.left hy)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (x y : FullGrid (Fin n) N) (hk : chartKeep C 0 label x) (hy : y.1 = x.1)
    (ψ : F →ₐ[K] ℂ) (q : MvPolynomial Σ₀ F) (P : (Fin n → ℕ) → MvPolynomial Σ₀ F)
    (hP : nodeTaylor (E := E) exp t C ψ.toRingHom q P)
    (hp : ∀ j, restrictPoints E.total (embeddingArrow ψ) (gridBlock 0 label x j) =
      exp (t.symm (gridLog e t 0 y j)))
    (u : Fin n → F) (A J : ℕ)
    {S : Set (Fin D → ℝ)} {eta ρ W : ℝ} (heta : 0 < eta) (hρ : 0 ≤ ρ) (hW : 1 ≤ W)
    (hg : generatorBalls (gridGenerators (E := E) exp e t 0 C) S eta ρ W)
    (hx : 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N y)) Sᶜ)
    (j : Fin D → ℕ) (hj : (∑ i, j i) ≤ J) :
    ψ (eval (discParameter u) (discLetter h₀ C label i₀ (Readout.shiftBlock h₀) Δ q A J x j)) =
      holoMultiDeriv (symbolDirections (shiftBasisMatrix h₀ e t (t.symm (ψ ∘ u)))) j
        (conjugatePolynomial ψ.toRingHom (nodeDiscPoly A (discParameter u) P)
          (gridGenerators (E := E) exp e t 0 C))
        (fun i => (Q484.FourierCut.gridPoint (flattenOne n N y) i : ℂ)) /
          ∏ i, ((j i).factorial : ℂ) := by
  let points := fun a => restrictPoints E.total (embeddingArrow ψ) (gridBlock 0 label x a)
  let z := ψ ∘ u
  let s := (x.1.val : ℂ) / N
  let T := nodeTuple (E := E) exp t C s points
  let f := fun ξ => eval (T ξ) (MvPolynomial.map ψ.toRingHom q)
  let b := ψ.toRingHom ∘ letterCoeff q (letterCoordinates C 0 label i₀ (Readout.shiftBlock h₀) Δ x)
  have hs := nodeComposition h₀ s z b f
    (nodeLetterGerm C hexp t Δ hΔ label i₀ (Readout.shiftBlock h₀) x hk ψ q)
  change ψ.toRingHom _ = _
  rw [nodeDiscMap_eval _ _ _ _ _ _ _ _ _ _ _ _ _ hj, if_pos hk]
  refine nodeJetCore A u ψ.toRingHom P _ _ _ _ _ hs ?_ ?_ j
  · have hm : ∀ᶠ ξ in 𝓝 (0 : Fin D → ℂ), ∀ a,
        (points a + exp (t.symm (fun r => nodeShear z ξ (Readout.shiftBlock h₀ a r)))).toMul.left
          (⊥ : PrimeSpectrum ℂ) ∈ C.U := by
      apply eventually_all.mpr
      intro a
      obtain ⟨_,_,ht,_⟩ := translatedSection C (points a) (chartOrbit_mem C ψ _ (hk a)) 0 hexp t
      have hlim : Tendsto (fun ξ => fun r => nodeShear z ξ (Readout.shiftBlock h₀ a r))
          (𝓝 0) (𝓝 0) :=
        tendsto_pi_nhds.mpr fun r => (tendsto_pi_nhds.mp (nodeShear_tendsto z)) _
      exact (hlim.eventually ht).mono fun _ hh => hh.choose
    filter_upwards [hm] with ξ hξ
    let Y := fun a => points a + exp (t.symm (fun r => nodeShear z ξ (Readout.shiftBlock h₀ a r)))
    have hc := hP (s + ξ i₀) Y hξ
    have hw : Tendsto (fun w : Fin n → ℂ => (s + ξ i₀) • w) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun w : Fin n → ℂ => (s + ξ i₀) • w) := by fun_prop
      simpa using hcont.tendsto 0
    filter_upwards [hw.eventually hc] with w hw'
    dsimp only [f,T]
    rw [nodeGridTuple exp e t C y z ξ points hp, hy, nodeTupleShift]
    simp only [nodeTuple, nodeShear, Equiv.apply_symm_apply, sub_zero, Y, s, ite_self,
      map_zero, add_zero, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum] at hw' ⊢
    refine hw'.congr_fun ?_
    intro a
    simp only [Sum.elim_inl]
    ring
  · have hl := hg (Q484.FourierCut.gridPoint (flattenOne n N y))
      (lt_of_lt_of_le (by linarith : eta < 3 * eta) hx)
    exact (polyBall ψ.toRingHom (nodeDiscPoly A (discParameter u) P) _ le_rfl hW
      hl.1 hl.2).1 _ (Metric.mem_closedBall_self hρ)

end Q484.Readout





