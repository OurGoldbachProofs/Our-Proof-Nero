import Q484.AddChange.GlobalArch
import Q484.AddChange.GlobalIdeal
import Q484.Local.EnvelopeIdeal

namespace Q484.AddChange
open NumberField Q484.Local Q484.Smooth
open scoped NumberField

/-- Denominator and archimedean tests for the same encoded letters.
The global denominator is only used where the register asks for one. -/
theorem registerLetters {L X W Y T A : Type} [Field L] [NumberField L] [Fintype X]
    (U : W → Matrix Y Y L) (source : W → Y → X)
    (encode : T → A → W) (bounded : A → Prop) {H : ℝ}
    (h : ∀ x, jointEnvelope (K := L)
      (fun q => ∃ w y z, source w y = x ∧ U w y z = q) H) :
    ∃ J : Ideal (𝓞 L), J ≠ ⊥ ∧ normalizedLogNorm J ≤ (Fintype.card X : ℝ) * H ∧
      (∀ t l, bounded l → ∀ i j, IdealClears J (U (encode t l) i j)) ∧
      (∀ t l, bounded l → ∀ τ : L →+* ℂ, ∀ i j,
        ‖τ (U (encode t l) i j)‖ ≤ Real.exp ((Module.finrank ℚ L : ℝ) * H)) := by
  classical
  choose I hne hc hden using fun x => (h x).ideal
  obtain ⟨hne',hc',hclear⟩ := global_ideal I H hne hc
  refine ⟨_,hne',hc',?_,?_⟩
  · intro t l _ i j
    exact hclear (source (encode t l) i) _ (hden _ _ ⟨encode t l,i,j,rfl,rfl⟩)
  · intro t l _ τ i j
    exact globalArch h (source (encode t l) i) _ ⟨encode t l,i,j,rfl,rfl⟩ τ

end Q484.AddChange
