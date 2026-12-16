import Q484.QuantFull.GraphReceiveProof
import Q484.OneEquation.GraphSamples

namespace Q484.QuantTheta
open Q484.Main Q484.Stopping Q484.Mixed Q484.Tensor Q484.Readout Q484.Quant
open Q484.CompareFull Q484.Upper Q484.Scales Q484.General Q484.PositiveSection
open scoped Classical

variable {ι L₀ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField L₀] [CharZero L₀] [IsUltrametricDist L₀] {r t : ℕ} {E : ℝ} {x₀ : ι → L₀}

set_option maxHeartbeats 3000000 in
/-- The zero graph already supplies the common sampling subgroup. Only the
frequency budget on the actual ordered tensor action is needed. -/
theorem budgetFromGraph (seq : QuantitativeInput r t E x₀) (τ : ℂ)
    (U₀ : Matrix ι ι ℂ) (v₁ : ι → ℂ) (A₁ C₁ : ℝ) (j i : ℕ)
    {d : ℕ} (e : Fin d ≃ Letter ι) {p n q : ℕ} {Γ : Type} :
    let k := Fintype.card ι * r
    let y := seq.powerStage A₁ i
    let F := powerForms k τ U₀ v₁ C₁ (y (t-1)) y j
    let P := primeWindowSet ⌊y j⌋₊
    let m := sampledIndex F P q
    let N := m^k
    let W := fun l : ↥P => reducedEquationLattice l.val F
    let V := equationSpace ℚ F ⊓ LinearMap.ker (integralForm ℚ (seq.c i))
    ConditionedAt (fun _ => Sum.inl ()) (sample k τ U₀ v₁) F P p k n q →
    ∀ (hq : q ∣ N) (hd : ∀ l : ↥P, l.val ∣ N)
      (B : ∀ l : ↥P, Submodule (ZMod l.val) ((Fin k → Letter ι) → ZMod l.val))
      (compl : ∀ l, IsCompl (W l) (B l))
      (M : Γ → ((Letter ι → ZMod N) ≃ₗ[ZMod N] (Letter ι → ZMod N)))
      (g : Γ → (Matrix (Fin d) (Fin d) (ZMod N))ˣ),
      (∀ γ, g γ = reindexUnit e (M γ)) →
      let S := samplingSubgroup (fun _ : Fin k => (Sum.inl () : Letter ι))
        P hq hd (fun l => pulledGraph (compl l) 0)
      (∀ γ, FrequencyBudget
        (S.map (orderedTensor (ZMod N) (Letter ι) k (M γ)).toAddEquiv.toAddMonoidHom)
        ((rationalLattice V).toAddSubgroup.map (reduceIntegral N)) (∏ l ∈ P, l)) →
      GraphBudget seq τ U₀ v₁ A₁ C₁ j i m e g := by
  intro k y F P m N W V cond hq hd B compl M g hg S freq
  obtain ⟨hi,_,hs⟩ := Q484.OneEquation.graph_samples cond hq hd B compl (fun _ => 0)
  exact ⟨S,hi,hs,fun γ => ⟨M γ,hg γ,freq γ⟩⟩

#print axioms budgetFromGraph
end Q484.QuantTheta
