import Q484.Stopping.ActualIndex
import Q484.Tensor.Index

namespace Q484.Upper
open Q484.Main Q484.Stopping
open scoped Classical

/-- The index test in Section 2 counts the character columns with their
full multiplicity. The second implication also handles a failed test
at a smaller, independently chosen threshold. -/
theorem event_frequency_test {V : Type*} [AddCommGroup V]
    (S W : AddSubgroup V) {E : Prop} {D : ℕ}
    (h : E → D ≤ (S ⊔ W).index) :
    (E → D ≤ (S ⊔ W).index ∧
      D * Nat.card W ≤ S.index * Nat.card ↥(S ⊓ W) ∧
      (S ⊓ W).relIndex W * D ≤ S.index) ∧
    (∀ T ≤ D, (S ⊔ W).index < T ∨
      S.index * Nat.card ↥(S ⊓ W) < T * Nat.card W ∨
      S.index < (S ⊓ W).relIndex W * T → ¬ E) := by
  constructor
  · intro he
    refine ⟨h he, ?_, ?_⟩
    · rw [Q484.Tensor.intersection_frequencies S W]
      exact Nat.mul_le_mul_right _ (h he)
    · exact (Nat.mul_le_mul_left _ (h he)).trans_eq
        (Q484.Tensor.intersection_index_mul S W)
  · intro T hT hf he
    have hi := hT.trans (h he)
    rcases hf with h₁ | h₂ | h₃
    · exact (not_lt_of_ge hi) h₁
    · rw [Q484.Tensor.intersection_frequencies S W] at h₂
      exact (not_lt_of_ge (Nat.mul_le_mul_right _ hi)) h₂
    · exact (not_lt_of_ge ((Nat.mul_le_mul_left _ hi).trans_eq
        (Q484.Tensor.intersection_index_mul S W))) h₃

/-- Specialize the multiplicity bounds and all three failure tests to
the relabelled sampling subgroup and the reduced integral solutions. -/
theorem actual_event_frequency_test {κ : Type} [Fintype κ] (e : κ) (pool : Finset ℕ)
    [∀ p : ↥pool, Fact p.val.Prime] {N q : ℕ} [NeZero N]
    (hqN : q ∣ N) (hd : ∀ l : ↥pool, l.val ∣ N) (F : Set (κ → ℤ))
    {G : Type} [Group G]
    (B : ∀ p : ↥pool, Submodule (ZMod p.val) (κ → ZMod p.val))
    (h : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val F) (B p))
    (ρ : ∀ p : ↥pool, G →* ((κ → ZMod p.val) ≃ₗ[ZMod p.val] (κ → ZMod p.val)))
    (r : ℕ) (g : G) (z : ∀ p : ↥pool, B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)
    (γ : (κ → ZMod N) ≃+ (κ → ZMod N))
    (hγ : ∀ p v, residueMap κ (hd p) (γ v) = ρ p g (residueMap κ (hd p) v))
    (y : ℕ) (hy : 0 < y) (hp : ∀ p ∈ pool, y ≤ p) :
    let S := (samplingSubgroup e pool hqN hd
      (fun p => pulledGraph (h p) (z p))).map γ.toAddMonoidHom
    let W := (integralSolutions F).toAddSubgroup.map (reduceIntegral N)
    let E := complementEvent (fun p : ↥pool => reducedEquationLattice p.val F) B h ρ r g z
    (E → y ^ r ≤ (S ⊔ W).index ∧
      y ^ r * Nat.card W ≤ S.index * Nat.card ↥(S ⊓ W) ∧
      (S ⊓ W).relIndex W * y ^ r ≤ S.index) ∧
    (∀ T ≤ y ^ r, (S ⊔ W).index < T ∨
      S.index * Nat.card ↥(S ⊓ W) < T * Nat.card W ∨
      S.index < (S ⊓ W).relIndex W * T → ¬ E) := by
  intro S W E
  exact event_frequency_test S W (E := E) (D := y ^ r)
    (fun he => actual_event_index e pool hqN hd F B h ρ r g z he γ hγ y hy hp)

end Q484.Upper
