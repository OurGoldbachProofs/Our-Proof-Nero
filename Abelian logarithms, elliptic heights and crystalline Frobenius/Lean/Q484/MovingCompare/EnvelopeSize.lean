import Q484.MovingCompare.WordSize
import Q484.Local.EnvelopeIdeal
import Q484.AddChange.GlobalArch

namespace Q484.MovingCompare
open Q484.Smooth Q484.Local Q484.AddChange
open scoped NumberField

theorem envelope_size {K X Ξ : Type} [Field K] [NumberField K] [Fintype X] [DecidableEq X]
    {n l length : ℕ} {x W B H : ℝ} {family : K → Prop}
    (Z : Ξ → Matrix X X K) (digits : Fin (n*l) × Bool → ℤ → List Ξ)
    (h : jointEnvelope family H)
    (hlen : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → (digits t u).length ≤ length)
    (hmem : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ a ∈ digits t u, ∀ i j, family (Z a i j))
    (hB : ((Fintype.card X : ℝ) * Real.exp ((Module.finrank ℚ K : ℝ) * H) + 1)^length ≤ B)
    (hlog : (length : ℝ) * H ≤ W * Real.log 2) :
    Nonempty (WordSize (n := n) (l := l) x Z digits W B) := by
  obtain ⟨J,hJ,hcost,hclear⟩ := h.ideal
  refine ⟨⟨J,hJ,length,Real.exp ((Module.finrank ℚ K : ℝ) * H),
    (Real.exp_pos _).le,hlen,?_,?_,hB,?_⟩⟩
  · exact fun t u hu a ha i j => hclear _ (hmem t u hu a ha i j)
  · intro t u hu a ha σ i j
    exact globalArch (family := fun _ : Unit => family) (fun _ => h) ()
      _ (hmem t u hu a ha i j) σ
  · exact (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg length)).trans hlog

end Q484.MovingCompare
