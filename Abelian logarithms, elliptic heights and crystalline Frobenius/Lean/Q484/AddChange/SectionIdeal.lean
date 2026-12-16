import Q484.Readout.IntegralSectionProduct
import Q484.AddChange.LetterIdeal

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.AddChange
open Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Smooth Q484.Readout

set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

/-- Keep the supplied derivations fixed while clearing every coordinate jet
of order at most J with the same ideal. -/
theorem section_ideal {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (F : Fin n → ρ → MvPolynomial ρ K),
      (∀ i j, MvPolynomial.aeval C.coord (F i j) = D i (C.coord j)) →
    ∃ a b : ℕ, 0 < b ∧
      ∀ {L : Type} [Field L] [NumberField L] [Algebra K L] (y : fieldRows E.total L)
        (hy : y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) (I : Ideal (𝓞 L)),
        (∀ u, IdealClears I (sectionValue C.U (C.coord u) y.toMul.left hy)) →
        ∀ (J : ℕ) (u : ρ) (k : Fin n → ℕ), (∑ i, k i) ≤ J →
          IdealClears (letterIdeal I 0 1 a b J)
            (sectionJet C (fun i => D i) y hy (C.coord u) k) := by
  letI := (sectionConstants C).toAlgebra
  dsimp only
  intro D F hF
  obtain ⟨b,hb,hb'⟩ := constantDen (fun p : Fin n × ρ => F p.1 p.2)
  let a := Finset.univ.sup (fun p : Fin n × ρ => (F p.1 p.2).totalDegree)
  refine ⟨a,b,hb,?_⟩
  intro L _ _ _ y hy I hw J u k hk
  let ev := sectionRing C y.toMul hy
  have hd (l : Fin n) (v : ρ) :
      IdealFlow (K := K) C.coord ev I (D l (C.coord v)) (I * (I ^ a * Ideal.span {(b : 𝓞 L)})) := by
    refine idealFlow_generator_deriv C.coord ev I _ (D l) v (F l v) (hF l v) a ?_ ?_
    · exact le_trans (Finset.le_sup (f := fun p : Fin n × ρ => (F p.1 p.2).totalDegree)
        (Finset.mem_univ (l,v))) (Nat.le_succ a)
    · intro m hm
      change IdealClears _ (sectionRing C y.toMul hy (sectionConstants C ((F l v).coeff m)))
      rw [sectionRing_constants]
      exact hb' L (l,v) m hm
  have hj : JetClears I (I ^ a * Ideal.span {(b : 𝓞 L)}) 1 J
      (sectionJet C (fun i => D i) y hy (C.coord u)) := by
    refine algebraicJet_clears_direct (fun l => D l) ev (C.coord u) ?_
    intro m _ q
    exact ((IdealFlow.gen (K := K) (X := C.coord) (ev := ev) (I := I) u).word D hd q).eval hw
  apply (hj k hk).restrict
  exact Ideal.mul_le_right.trans (Ideal.mul_mono
    (Ideal.mul_mono le_rfl (Ideal.pow_le_pow_right hk)) (factorialIdeal_anti hk))

end Q484.AddChange
