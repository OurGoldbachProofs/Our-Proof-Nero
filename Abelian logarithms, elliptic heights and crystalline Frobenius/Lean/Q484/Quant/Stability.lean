import Q484.Quant.Pool
import Q484.Quant.MinorSize
import Q484.Quant.ShearTests

namespace Q484.Quant
open Q484.Main Q484.Readout Q484.Stopping Filter Finset
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1400000 in
theorem window_stable (k : ℕ) (F : ℕ → Set (TensorWord ι k → ℤ))
    (y : ℕ → ℝ) (bits : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (hbits : Tendsto (fun i => (bits i : ℝ) * Real.log (y i) / y i) atTop (𝓝 0))
    (hrows : ∀ᶠ i in atTop, ∀ f ∈ F i, ∀ l, (f l).natAbs ≤ 2 ^ bits i)
    {β L a : ℝ} (hb : 0 < β) (hb' : β < 1) (hl : 0 < L) (hg : L * β < a) (V : ℝ)
    {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)] :
    let P := fun i => primeWindowSet ⌊y i⌋₊
    let W := fun i (l : ↥(P i)) => reducedEquationLattice l.val (F i)
    ∀ (B : ∀ i, ∀ l : ↥(P i), Submodule (ZMod l.val) (TensorWord ι k → ZMod l.val))
      [∀ i, ∀ l : ↥(P i), Fintype (B i l →ₗ[ZMod l.val] W i l)]
      (h : ∀ i, ∀ l : ↥(P i), IsCompl (W i l) (B i l))
      (ρ : ∀ i, ∀ l : ↥(P i), G i →* ((TensorWord ι k → ZMod l.val) ≃ₗ[ZMod l.val]
        (TensorWord ι k → ZMod l.val))),
      (∀ w : ι → ℤ, ∀ᶠ i in atTop, ∀ l : ↥(P i), ∃ g : G i,
        ∀ z : TensorWord ι k → ZMod l.val,
          ρ i l g z = ((intTensorShear k w).map (Int.castRingHom (ZMod l.val))).mulVec z) →
      (∀ᶠ i in atTop, ∀ z : ∀ l : ↥(P i), B i l →ₗ[ZMod l.val] W i l,
        ((univ.filter (fun g : G i => complementEvent (W i) (B i) (h i) (ρ i)
          (groupCount β (y i)) g z)).card : ℝ) / (univ : Finset (G i)).card ≤
          V * stageD β L (y i) ^ (-a)) →
      ∀ᶠ i in atTop, ∀ x : ι → ℂ, ∀ v ∈ equationSpace ℂ (F i),
        tensorShear k x v ∈ equationSpace ℂ (F i) := by
  intro P W B _ h ρ hρ upper
  apply eventual_shear_of_integral k atTop (fun i => equationSpace ℂ (F i))
  intro w
  obtain ⟨M,hM⟩ := intTensorShear_bound k w
  filter_upwards [hy.eventually (window_prime_invariance hb hb' hl hg V),
    minor_size (Fintype.card (TensorWord ι k)) M y bits hy hbits,
    hrows, hρ w, upper] with i ht hd hr hact hu
  obtain ⟨d,hsize,hminor⟩ := hd
  refine ht (F i) (intTensorShear k w)
    (tensorShear k (fun j => (w j : ℂ))).toLinearMap (intTensorShear_action k w)
    (2 ^ bits i) M d hr hM hminor hsize (B i) (h i) (ρ i) ?_ hu
  intro l
  obtain ⟨g,hg⟩ := hact l
  exact ⟨g,1,fun v => by rw [one_smul, hg]⟩

end Q484.Quant
