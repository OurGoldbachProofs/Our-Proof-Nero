import Q484.Readout.FlowRadius
import Q484.Readout.SectionProduct
import Q484.Readout.SectionPolynomial
import Q484.Readout.SectionPolynomialL
import Q484.Readout.IdealPolynomial
import Q484.Readout.SectionEval
import Q484.Readout.ConstantDen
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Smooth

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}

set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

theorem weightedSection [NumberField K]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) (hU : IsAffineOpen C.U)
    (c : E.parameters (Fin n)) (good : chartGood c)
    (gen : letI := (sectionConstants C).toAlgebra
           ∀ s : Γ(E.total.left,C.U), ∃ p : MvPolynomial ρ K, MvPolynomial.aeval C.coord p = s) :
    ∃ (a b m : ℕ) (M : ℝ) (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)),
    0 < b ∧ 1 ≤ M ∧
    SectionDirectionsL (E := E) C c good D ∧
    (letI := (sectionConstants C).toAlgebra
     ∃ D' : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U), D = fun i => ⇑(D' i)) ∧
    (∀ {L : Type} [Field L] [Algebra K L] (y : fieldRows E.total L)
      (hy : y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) (ψ : L →+* ℂ)
      {H : ℝ}, 1 ≤ H → (∀ u, ‖ψ (sectionValue C.U (C.coord u) y.toMul.left hy)‖ ≤ H) →
      ∀ u (w : Fin n → ℂ), ‖w‖ ≤ 1 / (2 * (M * H ^ m)) → ∃ z : ℂ,
        HasSum (fun k => ψ (sectionJet C D y hy (C.coord u) k) * ∏ l, w l ^ k l) z ∧
        ‖z‖ ≤ H * 2 ^ n) ∧
    (∀ {L : Type} [Field L] [Algebra K L] (y : fieldRows E.total L)
      (hy : y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) (ψ : L →+* ℂ)
      (u : ρ) (w : Fin n → ℂ) (z : ℂ), sectionTube C c good ψ y (C.coord u) w z →
      HasSum (fun k => ψ (sectionJet C D y hy (C.coord u) k) * ∏ l, w l ^ k l) z) ∧
    ∀ {L : Type} [Field L] [NumberField L] [Algebra K L] {T : Type} {d : ℕ}
      (ψ : T → L →+* ℂ) (w : T → Fin d → ℂ) (I : Ideal (𝓞 L)) (B : ℕ)
      (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
      (x : L) (_ : IdealClears I x) (y : Option (Fin n) → fieldRows E.total L)
      (hy : ∀ j, (y j).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
      (z : T → Unit ⊕ (Option (Fin n) × ρ) → ℂ),
      (∀ t, z t (.inl ()) = ψ t x + w t i) →
      (∀ t j u, HasSum (fun k => ψ t (sectionJet C D (y j) (hy j) (C.coord u) k) *
        ∏ l, (w t (e j l)) ^ k l) (z t (.inr (j,u)))) →
      (∀ j u, IdealClears I (sectionValue C.U (C.coord u) (y j).toMul.left (hy j))) →
      ∀ u, IntegralSeries ψ w I (I ^ a * Ideal.span {(b : 𝓞 L)}) B 1 (fun t => z t u) := by
  classical
  letI := (sectionConstants C).toAlgebra
  obtain ⟨D,F,hF,hdir,hD⟩ := sectionPolynomialL (E := E) C hU c good gen
  obtain ⟨b,hb,hb'⟩ := constantDen (fun p : Fin n × ρ => F p.1 p.2)
  let a := Finset.univ.sup (fun p : Fin n × ρ => (F p.1 p.2).totalDegree)
  obtain ⟨m,M,hM,hflow⟩ := flowRadius C.coord D F hF
  refine ⟨a,b,m,M,(fun i => D i),hb,hM,hdir,⟨D,rfl⟩,?_,?_,?_⟩
  · intro L _ _ y hy ψ H hH hx u w hw
    exact hflow (sectionRing C y.toMul hy) (sectionRing_constants C y.toMul hy) ψ hH hx u w hw
  · intro L _ _ y hy ψ u w z ht
    letI : Algebra K ℂ := (ψ.comp (algebraMap K L)).toAlgebra
    let σ : L →ₐ[K] ℂ := { ψ with commutes' := fun _ => rfl }
    obtain ⟨exp,h,R,W,hr,hm,hb',hz⟩ := ht
    rw [hz]
    exact sectionJet_radius C h (baseCoordinates ℂ c good) (fun l => D l) hD σ y hy
      (C.coord u) hm hb' w hr
  intro L _ _ _ T d ψ w I B i e x hx y hy z h0 ht hw
  refine productSeries ψ w I (I ^ a * Ideal.span {(b : 𝓞 L)}) B i e x hx
    (fun j u => sectionJet C (fun l => D l) (y j) (hy j) (C.coord u)) ?_ z h0 ht
  · intro j u
    let ev := sectionRing C (y j).toMul (hy j)
    have hd (l : Fin n) (v : ρ) :
        IdealFlow (K := K) C.coord ev I (D l (C.coord v)) (I * (I ^ a * Ideal.span {(b : 𝓞 L)})) := by
      refine idealFlow_generator_deriv C.coord ev I _ (D l) v (F l v) (hF l v) a ?_ ?_
      · exact le_trans (Finset.le_sup (f := fun p : Fin n × ρ => (F p.1 p.2).totalDegree)
          (Finset.mem_univ (l,v))) (Nat.le_succ a)
      · intro m hm
        change IdealClears _ (sectionRing C (y j).toMul (hy j) (sectionConstants C ((F l v).coeff m)))
        rw [sectionRing_constants]
        exact hb' L (l,v) m hm
    refine algebraicJet_clears_direct (fun l => D l) ev (C.coord u) ?_
    intro m _ q
    exact ((IdealFlow.gen (K := K) (X := C.coord) (ev := ev) (I := I) u).word D hd q).eval (hw j)

end Q484.Readout

