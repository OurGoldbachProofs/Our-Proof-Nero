import Q484.Readout.RowAnalytic
import Q484.Readout.FlowLift
import Q484.Readout.FlowUniform
import Q484.Readout.FlowMass

namespace Q484.Readout
open MvPolynomial

set_option maxHeartbeats 1500000 in
theorem flowRadius {K R ρ : Type} [Field K] [NumberField K] [CommRing R] [Algebra K R]
    [Fintype ρ] {n : ℕ} (x : ρ → R) (D : Fin n → Derivation K R R)
    (P : Fin n → ρ → MvPolynomial ρ K) (hp : ∀ i j, aeval x (P i j) = D i (x j)) :
    ∃ (a : ℕ) (C : ℝ), 1 ≤ C ∧
    ∀ {L : Type} [Field L] [Algebra K L] (ev : R →+* L)
      (_ : ∀ b : K, ev (algebraMap K R b) = algebraMap K L b)
      (ψ : L →+* ℂ) {H : ℝ}, 1 ≤ H → (∀ i, ‖ψ (ev (x i))‖ ≤ H) →
      ∀ j (w : Fin n → ℂ), ‖w‖ ≤ 1 / (2 * (C * H ^ a)) →
      ∃ z : ℂ, HasSum (fun k => ψ (algebraicJet (fun i => D i) ev (x j) k) * ∏ l, w l ^ k l) z ∧
        ‖z‖ ≤ H * 2 ^ n := by
  classical
  obtain ⟨B,hB,hP⟩ := flowUniform P
  let a := Finset.univ.sup (fun q : Fin n × ρ => (P q.1 q.2).totalDegree)
  let M := (Fintype.card ρ : ℝ) * B * ((a : ℝ) + 1)
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨a,1 + M * n,le_add_of_nonneg_right (by positivity),?_⟩
  intro L _ _ ev he ψ H hH hx j w hw
  refine rowAnalytic ψ (fun i => D i) ev (x j) hH hM ?_ w hw
  intro m u
  let p := wordDeriv (fun i q => ∑ l, P i l * pderiv l q) u (X j)
  have hd (i : Fin n) (l : ρ) : (P i l).totalDegree ≤ a :=
    Finset.le_sup (f := fun q : Fin n × ρ => (P q.1 q.2).totalDegree) (Finset.mem_univ (i,l))
  obtain ⟨hdeg,hmass⟩ := flowMass_word (ψ.comp (algebraMap K L)) P (zero_le_one.trans hB)
    (hP _) hd j u
  have heq : wordDeriv (fun i => D i) u (x j) = aeval x p := by
    simpa only [aeval_X] using flowLift_word x D P (fun i l => (hp i l).symm) u (X j)
  rw [heq, flowEval ev he ψ x p, Nat.mul_comm a m]
  refine rowFlowPolynomial _ _ hH hx ?_ hmass
  unfold totalDegree
  rw [support_map_of_injective p (ψ.comp (algebraMap K L)).injective]
  exact hdeg

end Q484.Readout

