import Q484.JointCrystal.CurveStableSelected

namespace Q484.JointCrystal
open Q484.General Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter Finset
open scoped Classical

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem curve_stable_sequence {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : κ) (x : κ → ℂ) (hx : x e ≠ 0) (initial : Set (κ → ℤ))
    (hG : ∀ f ∈ initial, ∀ i, (f i).natAbs ≤ 1)
    (hz : ∀ f ∈ initial, integralForm ℂ f x = 0)
    {k : ℕ} (hk : 0 < k) {p b d : ℕ} (hp : p.Prime)
    (hd : d = Fintype.card κ) (hb : 0 < b)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (pool : ℕ → ℕ → Finset ℕ)
    (hP : ∀ᶠ r in atTop, ∀ j < d, pool r j ⊆ primeWindowSet (window b r j) ∧
      δ * ((primeWindowSet (window b r j)).card : ℝ) ≤ ((pool r j).card : ℝ)) :
    ∃ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => degree b r (j r)) atTop atTop ∧
      (∀ᶠ r in atTop, DenseSelectedAt e x initial k p b d r (j r) (q r) (pool r (j r))) ∧
      let P := fun r => pool r (j r)
      ∀ [∀ r, ∀ l : ↥(P r), Fact l.val.Prime] (M L₀ : ℕ) (a : ℝ) (_ : 1 / (b : ℝ) ≤ a)
    {K : Type} [Field K] [NumberField K]
    {L : ℕ → Type} [∀ r, Field (L r)] [∀ r, NumberField (L r)]
    [∀ r, Algebra K (L r)] [∀ r, IsScalarTower ℚ K (L r)]
    [∀ r, FiniteDimensional K (L r)] [∀ r, IsGalois K (L r)]
    [∀ r, Fintype (L r ≃ₐ[K] L r)],
    let F := fun r => Q484.General.stageSystem x initial d (level b d) (cutoff b) r (j r)
    let N := fun r => (sampledIndex (F r) (P r) (q r))^k
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (κ → ZMod l.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (h : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l))
      (ρ : ∀ r, ∀ l : ↥(P r), (L r ≃ₐ[K] L r) →*
        ((κ → ZMod l.val) ≃ₗ[ZMod l.val] (κ → ZMod l.val))),
      (∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r)
        (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ∃ σ : (L r ≃ₐ[K] L r) →* CoordinateAut κ (N r),
          (∀ l, ρ r l = reduceRepresentation (hdv l) σ) ∧
          Nonempty (NodeOrbitData e (P r) haux hdv (F r) (B r) (h r) σ
            (Q484.Scales.count b r (j r)) (window b r (j r)) z
            ((degree b r (j r) : ℝ)^(-a)))) →
      ∀ᶠ r in atTop, ∃ U ⊆ P r, M + L₀ * prevBits b r (j r) < U.card ∧
        ∀ p : ↥(P r), p.val ∈ U → ∀ g : L r ≃ₐ[K] L r,
        ∀ y ∈ equationSpace (ZMod p.val) (F r),
          ρ r p g y ∈ equationSpace (ZMod p.val) (F r) := by
  obtain ⟨j,q,hN,hD,sel⟩ := dense_selected_sequence e x hx initial hG hz hk hp hd hb hδ pool hP
  refine ⟨j,q,hN,hD,sel,?_⟩
  intro P inst M L₀ a ha K _ _ L _ _ _ _ _ _ _
  refine curve_stable_selected (P := P) (K := K) (L := L) sel M L₀ hd hδ hδ1 ?_ hb a ha
  filter_upwards [hP,sel] with r h hr
  exact h _ hr.stage

end Q484.JointCrystal
