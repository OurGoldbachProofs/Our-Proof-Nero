import Q484.JointCrystal.CurveStableImage
import Q484.JointCrystal.CurveStableSelected

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Upper
open Q484.General Q484.Main Q484.Scales Filter Finset
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {k : ℕ}

theorem curve_tests_selected (e₀ : ℤ)
    {e : (FrameWord I (PairIndex I) k)} {x : (FrameWord I (PairIndex I) k) → ℂ} {initial : Set ((FrameWord I (PairIndex I) k) → ℤ)} {k₀ p b d : ℕ}
    {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} [∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e x initial k₀ p b d r (j r) (q r) (P r))
    (R T : ℕ) (hd : d = Fintype.card (FrameWord I (PairIndex I) k))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, let y := window b r (j r); P r ⊆ primeWindowSet y ∧
      δ * ((primeWindowSet y).card : ℝ) ≤ ((P r).card : ℝ))
    (hb : 0 < b) (a : ℝ) (ha : 1 / (b : ℝ) ≤ a)
    {K : Type} [Field K] [NumberField K]
    {L : ℕ → Type} [∀ r, Field (L r)] [∀ r, NumberField (L r)]
    [∀ r, Algebra K (L r)] [∀ r, IsScalarTower ℚ K (L r)]
    [∀ r, FiniteDimensional K (L r)] [∀ r, IsGalois K (L r)]
    [∀ r, Fintype (L r ≃ₐ[K] L r)] :
    let F := fun r => Q484.General.stageSystem x initial d (level b d) (cutoff b) r (j r)
    let N := fun r => (sampledIndex (F r) (P r) (q r))^k₀
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) ((FrameWord I (PairIndex I) k) → ZMod l.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (h : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l))
      (ρ : ∀ r, ∀ l : ↥(P r), (L r ≃ₐ[K] L r) →*
        (((FrameWord I (PairIndex I) k) → ZMod l.val) ≃ₗ[ZMod l.val] ((FrameWord I (PairIndex I) k) → ZMod l.val))),
      (∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r)
        (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ∃ σ : (L r ≃ₐ[K] L r) →* CoordinateAut (FrameWord I (PairIndex I) k) (N r),
          (∀ l, ρ r l = reduceRepresentation (hdv l) σ) ∧
          Nonempty (ActualColumnImage I k e₀ (P r) hdv σ) ∧
          Nonempty (NodeOrbitData e (P r) haux hdv (F r) (B r) (h r) σ
            (Q484.Scales.count b r (j r)) (window b r (j r)) z
            ((degree b r (j r) : ℝ)^(-a)))) →
      ∀ᶠ r in atTop, ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
        R * prevBits b r (j r) + T < S.card ∧
        curveTests (fun a : PairIndex I => a.val.1) (fun a => a.val.2) e₀ k (F r) S := by
  intro F N W B _ h ρ models
  have stable := curve_stable_selected (K := K) (L := L) sel T R hd hδ hδ1 hp hb a ha
    B h ρ (by
      filter_upwards [models] with r hr
      intro inst haux hdv z
      obtain ⟨σ,he,_,data⟩ := hr haux hdv z
      exact ⟨σ,he,data⟩)
  filter_upwards [sel,models,stable] with r hs hm ht
  obtain ⟨_,_,_,_,_,hN,haux,hdv,_⟩ := hs.sampling
  letI : NeZero (N r) := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨σ,he,⟨C⟩,_⟩ := hm haux hdv 0
  apply C.tests
  rw [show ρ r = fun l => reduceRepresentation (hdv l) σ from funext he] at ht
  rwa [Nat.add_comm]

end Q484.JointCrystal

