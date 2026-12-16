import Q484.Readout.FlowRadius
import Q484.Readout.SectionEval
import Q484.Readout.GridJetValues
import Q484.Readout.RowFlowValue

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout MvPolynomial

private theorem sectionArch_scalar {M H : ℝ} {n a l J : ℕ}
    (hM : 0 ≤ M) (hH : 0 ≤ H) (hl : l ≤ J) :
    Real.exp H * (M * Real.exp H ^ a * n) ^ l ≤
      Real.exp (J * Real.log (1 + M * n) + (1 + (J : ℝ) * a) * H) := by
  have h1 : 1 ≤ 1 + M * n := le_add_of_nonneg_right (by positivity)
  have h2 : 1 ≤ (1 + M * n) * Real.exp H ^ a :=
    one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ (Real.one_le_exp_iff.mpr hH))
  have hb : M * Real.exp H ^ a * n ≤ (1 + M * n) * Real.exp H ^ a := by
    nlinarith [show 0 ≤ Real.exp H ^ a by positivity]
  refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hb l).trans
    (pow_le_pow_right₀ h2 hl)) (Real.exp_pos H).le).trans_eq ?_
  rw [show (J : ℝ) * Real.log (1 + M * n) + (1 + (J : ℝ) * a) * H =
      H + J * (Real.log (1 + M * n) + a * H) by ring,
    Real.exp_add, Real.exp_nat_mul, Real.exp_add, Real.exp_nat_mul,
    Real.exp_log (zero_lt_one.trans_le h1)]

set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

private theorem sectionArch_ring {K R ρ : Type} [Field K] [NumberField K] [CommRing R]
    [Algebra K R] [Fintype ρ] {n : ℕ} (x : ρ → R) (D : Fin n → Derivation K R R)
    (P : Fin n → ρ → MvPolynomial ρ K) (hp : ∀ i j, aeval x (P i j) = D i (x j)) :
    ∃ (a : ℕ) (C : ℝ), 1 ≤ C ∧
    ∀ {L : Type} [Field L] [Algebra K L] (ev : R →+* L)
      (_ : ∀ b : K, ev (algebraMap K R b) = algebraMap K L b)
      (ψ : L →+* ℂ) {H : ℝ}, 0 ≤ H → (∀ i, ‖ψ (ev (x i))‖ ≤ Real.exp H) →
      ∀ (J : ℕ) j (k : Fin n → ℕ), (∑ i, k i) ≤ J →
      ‖ψ (algebraicJet (fun i => D i) ev (x j) k)‖ ≤
        Real.exp (J * Real.log C + (1 + (J : ℝ) * a) * H) := by
  classical
  obtain ⟨B,hB,hP⟩ := flowUniform P
  let a := Finset.univ.sup (fun q : Fin n × ρ => (P q.1 q.2).totalDegree)
  let M := (Fintype.card ρ : ℝ) * B * ((a : ℝ) + 1)
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨a,1 + M * n,le_add_of_nonneg_right (by positivity),?_⟩
  intro L _ _ ev he ψ H hH hx J j k hk
  refine (rowFlowValue (a := a) ψ (fun i => D i) ev (x j) (Real.one_le_exp_iff.mpr hH) hM ?_ k).trans (sectionArch_scalar (a := a) (n := n) hM hH hk)
  intro m u
  let p := wordDeriv (fun i q => ∑ l, P i l * pderiv l q) u (X j)
  have hd (i : Fin n) (l : ρ) : (P i l).totalDegree ≤ a :=
    Finset.le_sup (f := fun q : Fin n × ρ => (P q.1 q.2).totalDegree) (Finset.mem_univ (i,l))
  obtain ⟨hdeg,hmass⟩ := flowMass_word (ψ.comp (algebraMap K L)) P (zero_le_one.trans hB)
    (hP _) hd j u
  have heq : wordDeriv (fun i => D i) u (x j) = aeval x p := by
    simpa only [aeval_X] using flowLift_word x D P (fun i l => (hp i l).symm) u (X j)
  rw [heq, flowEval ev he ψ x p, Nat.mul_comm a m]
  refine rowFlowPolynomial _ _ (Real.one_le_exp_iff.mpr hH) hx ?_ hmass
  unfold totalDegree
  rw [support_map_of_injective p (ψ.comp (algebraMap K L)).injective]
  exact hdeg

theorem sectionArch {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (F : Fin n → ρ → MvPolynomial ρ K)
      (_ : ∀ i j, aeval C.coord (F i j) = D i (C.coord j)),
    ∃ (m : ℕ) (M : ℝ), 1 ≤ M ∧
    ∀ {L : Type} [Field L] [Algebra K L] (y : fieldRows E.total L)
      (hy : y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) (ψ : L →+* ℂ)
      {H : ℝ}, 0 ≤ H →
      (∀ u, ‖ψ (sectionValue C.U (C.coord u) y.toMul.left hy)‖ ≤ Real.exp H) →
      ∀ (J : ℕ) u (k : Fin n → ℕ), (∑ i, k i) ≤ J →
        ‖ψ (sectionJet C (fun i => D i) y hy (C.coord u) k)‖ ≤
          Real.exp (J * Real.log M + (1 + (J : ℝ) * m) * H) := by
  letI := (sectionConstants C).toAlgebra
  intro D F hF
  obtain ⟨m,M,hM,h⟩ := sectionArch_ring C.coord D F hF
  refine ⟨m,M,hM,?_⟩
  intro L _ _ y hy ψ H hH hx J u k hk
  exact h (sectionRing C y.toMul hy) (sectionRing_constants C y.toMul hy) ψ hH hx J u k hk

end Q484.AddChange
