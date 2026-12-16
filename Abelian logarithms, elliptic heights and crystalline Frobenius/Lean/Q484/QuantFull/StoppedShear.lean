import Q484.QuantFull.Stopped
import Q484.Quant.Stability

namespace Q484.QuantTheta
open Q484.Main Q484.Readout Q484.Stopping Q484.Quant Filter Finset
open scoped Classical Topology

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] [IsUltrametricDist K] {r u : ℕ} {E : ℝ} {z : ι → K}
    {seq : QuantitativeInput r u E z} {A C β L a : ℝ}
    {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ} {p : ℕ} {stage q m : ℕ → ℕ}

set_option maxHeartbeats 2500000 in
theorem stoppedShearFinite (hA : 1 ≤ A) (hr : 0 < r)
    (stop : Stopped seq A C τ U v p stage q m)
    (hb : 0 < β) (hb' : β < 1) (hl : 0 < L) (hg : L * β < a) (V : ℝ) :
    ∃ tests : Finset (ι → ℤ), ∀ᶠ i in atTop,
      let k := Fintype.card ι * r
      let y := seq.powerStage A i (stage i)
      let F := powerForms k τ U v C (seq.powerStage A i (u-1)) (seq.powerStage A i) (stage i)
      let P := primeWindowSet ⌊y⌋₊
      let W := fun l : ↥P => reducedEquationLattice l.val F
      ∀ {G : Type} [Group G] [Fintype G]
        (B : ∀ l : ↥P, Submodule (ZMod l.val) (TensorWord ι k → ZMod l.val))
        [∀ l : ↥P, Fintype (B l →ₗ[ZMod l.val] W l)]
        (h : ∀ l : ↥P, IsCompl (W l) (B l))
        (ρ : ∀ l : ↥P, G →* ((TensorWord ι k → ZMod l.val) ≃ₗ[ZMod l.val]
          (TensorWord ι k → ZMod l.val))),
        (∀ w ∈ tests, ∀ l : ↥P, ∃ (g : G) (c : ZMod l.val),
          ∀ z : TensorWord ι k → ZMod l.val,
            ((intTensorShear k w).map (Int.castRingHom (ZMod l.val))).mulVec z = c • ρ l g z) →
        (∀ z : ∀ l : ↥P, B l →ₗ[ZMod l.val] W l,
          ((univ.filter (fun g : G => complementEvent W B h ρ (groupCount β y) g z)).card : ℝ) /
            (univ : Finset G).card ≤ V * stageD β L y ^ (-a)) →
        ∀ x : ι → ℂ, ∀ t ∈ equationSpace ℂ F, tensorShear k x t ∈ equationSpace ℂ F := by
  let k := Fintype.card ι * r
  let y := fun i => seq.powerStage A i (stage i)
  let bits := fun i => seq.rowBits A 4 i (stage i)
  have hk : 1 ≤ ((Fintype.card ι * r : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card ι * r from Nat.mul_pos Fintype.card_pos hr)
  obtain ⟨hy,hbits⟩ := seq.moving_stage hk hA (show (0:ℝ) ≤ 4 by norm_num) stage
    (stop.range.mono fun _ hi => hi.1)
  obtain ⟨tests,htst⟩ := shear_tests ι k
  choose bound hbound using fun w : ι → ℤ => intTensorShear_bound k w
  let M := tests.sup bound
  have hbound' (w) (hw : w ∈ tests) (i j) : |intTensorShear k w i j| ≤ (M:ℤ) :=
    (hbound w i j).trans (by exact_mod_cast (Finset.le_sup (f := bound) hw))
  refine ⟨tests,?_⟩
  unfold Stopped at stop
  filter_upwards [stop,hy.eventually (window_prime_invariance hb hb' hl hg V),
    minor_size (Fintype.card (TensorWord ι k)) M y bits hy hbits] with i hs ht hd
  intro k₁ y₁ F P W G _ _ B _ hB ρ hρ hu
  obtain ⟨d,hsize,hminor⟩ := hd
  apply htst _
  intro w hw
  exact ht F (intTensorShear k w) (tensorShear k (fun j => (w j : ℂ))).toLinearMap
    (intTensorShear_action k w) (2 ^ bits i) M d hs.2.2.2.2.1 (hbound' w hw)
    hminor hsize B hB ρ (hρ w hw) hu

set_option maxHeartbeats 2500000 in
theorem stoppedShear (hA : 1 ≤ A) (hr : 0 < r)
    (stop : Stopped seq A C τ U v p stage q m)
    (hb : 0 < β) (hb' : β < 1) (hl : 0 < L) (hg : L * β < a) (V : ℝ) :
    ∀ᶠ i in atTop,
      let k := Fintype.card ι * r
      let y := seq.powerStage A i (stage i)
      let F := powerForms k τ U v C (seq.powerStage A i (u-1)) (seq.powerStage A i) (stage i)
      let P := primeWindowSet ⌊y⌋₊
      let W := fun l : ↥P => reducedEquationLattice l.val F
      ∀ {G : Type} [Group G] [Fintype G]
        (B : ∀ l : ↥P, Submodule (ZMod l.val) (TensorWord ι k → ZMod l.val))
        [∀ l : ↥P, Fintype (B l →ₗ[ZMod l.val] W l)]
        (h : ∀ l : ↥P, IsCompl (W l) (B l))
        (ρ : ∀ l : ↥P, G →* ((TensorWord ι k → ZMod l.val) ≃ₗ[ZMod l.val]
          (TensorWord ι k → ZMod l.val))),
        (∀ w : ι → ℤ, ∀ l : ↥P, ∃ (g : G) (c : ZMod l.val),
          ∀ z : TensorWord ι k → ZMod l.val,
            ((intTensorShear k w).map (Int.castRingHom (ZMod l.val))).mulVec z = c • ρ l g z) →
        (∀ z : ∀ l : ↥P, B l →ₗ[ZMod l.val] W l,
          ((univ.filter (fun g : G => complementEvent W B h ρ (groupCount β y) g z)).card : ℝ) /
            (univ : Finset G).card ≤ V * stageD β L y ^ (-a)) →
        ∀ x : ι → ℂ, ∀ t ∈ equationSpace ℂ F, tensorShear k x t ∈ equationSpace ℂ F := by
  obtain ⟨tests,h⟩ := stoppedShearFinite hA hr stop hb hb' hl hg V
  filter_upwards [h] with i hi
  intro k y F P W G _ _ B _ hB ρ hρ hu
  exact hi B hB ρ (fun w _ => hρ w) hu

end Q484.QuantTheta
