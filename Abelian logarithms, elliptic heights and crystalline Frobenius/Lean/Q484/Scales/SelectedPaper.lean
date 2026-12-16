import Q484.Scales.Conditioning
import Q484.Scales.LeastBasis
import Q484.Scales.IntegerGrid

namespace Q484.Scales
open Filter Asymptotics Q484.Main Q484.Stopping
open scoped Classical

def OperatorConditioned {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : κ) (h : κ → ℂ) (F : Set (κ → ℤ)) (P : Finset ℕ) (p k q : ℕ)
    : Prop :=
    let m := sampledIndex F P q
    let N := m ^ k
    let H := Real.exp (((k:ℝ)+6+2*k*Fintype.card κ)*m*Real.log m)
    ∃ (hqN : q ∣ N) (hd : ∀ l : ↥P, l.val ∣ N),
      ∀ C : ∀ l : ↥P, Submodule (ZMod l.val) (κ → ZMod l.val),
      (∀ l : ↥P, IsCompl (reducedEquationLattice l.val F) (C l)) →
      let S := samplingSubgroup e P hqN hd C
      S.index = m ∧ ¬ p ∣ m ∧ ∀ [NeZero N] [Fintype S],
        let A := sampleJets (latticePair S) (latticeNode h) m
        ∃ T : Matrix (Multiplicative (κ → ZMod N)) (Multiplicative S × Fin m) ℂ,
          T * A = 1 ∧ A * T = 1 ∧
          ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ H ∧
          ‖(Matrix.toEuclideanLin T).toContinuousLinearMap‖ ≤ H

theorem operator_conditioned_of {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {h : κ → ℂ} {F : Set (κ → ℤ)} {P : Finset ℕ} {p k n q : ℕ}
    (hs : ConditionedAt e h F P p k n q) : OperatorConditioned e h F P p k q :=
  conditioned_operator hs

/-- The inverse bound and the scale estimates use exactly the same primes,
integral lattices, and moduli for every choice of complementary subspaces. -/
theorem selected_paper_sequence {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 0 < k) {τ : ℂ} (hτ : τ ≠ 0)
    (U : Matrix ι ι ℂ) (v : ι → ℂ) {p b d : ℕ} (hp : p.Prime)
    (hd : d = Fintype.card (Fin k → Letter ι)) (hb : 0 < b) :
    ∃ j q : ℕ → ℕ,
      let F := fun i => stageSystem k τ U v d (level b d) (cutoff b) i (j i)
      let P := fun i => primeWindowSet (window b i (j i))
      let m := fun i => sampledIndex (F i) (P i) (q i)
      let D := fun i => degree b i (j i)
      let N := fun i => m i ^ k
      let e := fun _ : Fin k => (Sum.inl () : Letter ι)
      PaperScale m D ∧ Tendsto N atTop atTop ∧
      ((fun i => Real.log (leastBasisHeight (F i) : ℝ)) =o[atTop] (fun i => Real.log (D i : ℝ))) ∧
      ∀ᶠ i in atTop, SelectedAt k τ U v p b d i (j i) (q i) ∧
        OperatorConditioned e (sample k τ U v) (F i) (P i) p k (q i) := by
  subst d
  obtain ⟨j, q, _, _, hs⟩ := selected_sequence hk hτ U v hp rfl hb
  have h := (selected_scales hb hs).1
  refine ⟨j, q, h, h.modulus_top hk, leastBasisHeight_littleO hb hs, ?_⟩
  filter_upwards [hs] with i hi
  exact ⟨hi, operator_conditioned_of hi.sampling⟩

end Q484.Scales

