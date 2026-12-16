import Q484.Stopping.NodeRegisters
import Q484.Main.SelectedSequence
import Q484.Upper.LatticeRegisters

namespace Q484.Stopping
open Q484.Main Q484.Criterion Q484.Upper Q484.Scales Q484.Readout Module
open scoped Classical

set_option maxHeartbeats 2400000 in
theorem selected_node_split {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ}
    {p b d n j q : ℕ} (hs : SelectedAt k τ U v p b d n j q)
    (N : ℕ) [NeZero N] :
    let F := stageSystem k τ U v d (level b d) (cutoff b) n j
    let κ := Fin k → Letter ι
    ∃ (w : ℕ) (B : Basis (Fin w) ℤ (integralSolutions F))
      (f : (Fin w → ZMod N) →+ (κ → ZMod N)) (r : (κ → ZMod N) →+ (Fin w → ZMod N)),
      0 < w ∧ w ≤ d ∧
      (∀ i y, |(B i : κ → ℤ) y| ≤ (2:ℤ)^Scales.count b n j) ∧
      Function.LeftInverse r f ∧
      f.range = (integralSolutions F).toAddSubgroup.map (reduceIntegral N) ∧
      (∀ x : Fin w → ℤ, f (reduceIntegral N x) = reduceIntegral N (B.equivFun.symm x).val) ∧
      ∀ (S₀ : AddSubgroup (κ → ZMod N)) (m D : ℕ), S₀.index = m →
        ∀ g : (κ → ZMod N) ≃+ (κ → ZMod N),
        let S := S₀.map g.toAddMonoidHom
        FrequencyBudget S ((integralSolutions F).toAddSubgroup.map (reduceIntegral N)) D →
        let T := (S ⊓ f.range).comap S.subtype
        S.index = m ∧ FrequencyBudget S f.range D ∧
        D ≤ (S ⊔ f.range).index ∧
        N ^ Fintype.card κ = Nat.card (S ⧸ T) * (S ⊔ f.range).index * N ^ w := by
  intro F κ
  obtain ⟨hw,hd,w,B,hB,_⟩ := hs.basis
  have he : finrank ℤ (integralSolutions F) = w := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  obtain ⟨f,r,hr,hf,hx⟩ := node_split (N := N) F B
  refine ⟨w,B,f,r,he ▸ hw,he ▸ hd,hB,hr,hf,hx,?_⟩
  intro S₀ m D hm g S h
  rw [← hf] at h
  obtain ⟨hi,hb,hc⟩ := latticeRegisters S₀ g hm f r hr h
  exact ⟨hi,h,hb,hc⟩

end Q484.Stopping
