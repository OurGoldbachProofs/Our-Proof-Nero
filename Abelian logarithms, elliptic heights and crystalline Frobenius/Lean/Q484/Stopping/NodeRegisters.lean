import Q484.Stopping.NodeSplit

namespace Q484.Stopping
open Q484.Main Q484.Criterion Q484.Upper Q484.Compression Module
open scoped Classical
variable {κ : Type} [Fintype κ] {N w : ℕ} [NeZero N]

theorem node_registers (F : Set (κ → ℤ)) (B : Basis (Fin w) ℤ (integralSolutions F)) :
    ∃ (f : (Fin w → ZMod N) →+ (κ → ZMod N)) (r : (κ → ZMod N) →+ (Fin w → ZMod N)),
      Function.LeftInverse r f ∧
      f.range = (integralSolutions F).toAddSubgroup.map (reduceIntegral N) ∧
      (∀ x : Fin w → ℤ, f (reduceIntegral N x) = reduceIntegral N (B.equivFun.symm x).val) ∧
      ∀ (S : AddSubgroup (κ → ZMod N)) (m D : ℕ), S.index = m →
        FrequencyBudget S ((integralSolutions F).toAddSubgroup.map (reduceIntegral N)) D →
        let T := (S ⊓ f.range).comap S.subtype
        FrequencyBudget S f.range D ∧
        m * Nat.card (S.comap f) = (S ⊔ f.range).index * N ^ w ∧
        Nat.card (S ⧸ T) * ((S ⊔ f.range).index * N ^ w) = N ^ Fintype.card κ ∧
        ∃ e : S ≃ (S ⧸ T) × (S.comap f), ∀ x : S,
          r x.val = r (cosetRep T (e x).1).val + (e x).2.val := by
  obtain ⟨f,r,hr,hf,he⟩ := node_split (N := N) F B
  refine ⟨f,r,hr,hf,he,?_⟩
  intro S m D hm h T
  rw [← hf] at h
  obtain ⟨_,ha,hb,hc⟩ := frequencyRegisters S f r hr hm h
  refine ⟨h,by simpa only [Fintype.card_fin] using ha,?_,hc⟩
  exact hb.trans (by rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card])

end Q484.Stopping
