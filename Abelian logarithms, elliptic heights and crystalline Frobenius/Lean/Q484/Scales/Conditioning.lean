import Q484.Scales.Operator
import Q484.Main.SelectedSequence

namespace Q484.Scales
open Q484.Main Q484.Stopping
open scoped Classical

theorem conditioned_operator {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {h : κ → ℂ} {F : Set (κ → ℤ)} {P : Finset ℕ} {p k n q : ℕ}
    (hs : ConditionedAt e h F P p k n q) :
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
          ‖(Matrix.toEuclideanLin T).toContinuousLinearMap‖ ≤ H := by
  intro m N H
  obtain ⟨_, _, _, _, _, _, hqN, hd, hC⟩ := hs
  refine ⟨hqN, hd, ?_⟩
  intro C hc S
  obtain ⟨hi, hp, hb⟩ := hC C hc
  refine ⟨hi, hp, ?_⟩
  intro _ _
  have hm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hz
    apply hp
    change p ∣ m
    rw [hz]
    exact dvd_zero p
  exact sampled_operator hm rfl hi hb

end Q484.Scales
