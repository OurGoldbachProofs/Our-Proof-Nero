import Q484.JointCrystal.CurveNodeModels

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Upper Q484.Criterion
open Q484.General Q484.Scales Filter
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {k : ℕ}
local notation "Wrd" => FrameWord I (PairIndex I)

theorem CurveNodeModels.of_columns
    (e₀ : ℤ) (e : Wrd k) (x : Wrd k → ℂ)
    (initial : Set (Wrd k → ℤ)) (k₀ b d : ℕ) (j q : ℕ → ℕ) (P : ℕ → Finset ℕ)
    [∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (a : ℝ) (ha : 1 / (b : ℝ) ≤ a)
    {K : Type} [Field K] [NumberField K]
    {L : ℕ → Type} [∀ r, Field (L r)] [∀ r, NumberField (L r)]
    [∀ r, Algebra K (L r)] [∀ r, IsScalarTower ℚ K (L r)]
    [∀ r, FiniteDimensional K (L r)] [∀ r, IsGalois K (L r)]
    [∀ r, Fintype (L r ≃ₐ[K] L r)] :
    let F := fun r => stageSystem x initial d (level b d) (cutoff b) r (j r)
    let N := fun r => (Q484.Main.sampledIndex (F r) (P r) (q r))^k₀
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ [∀ r, NeZero (N r)] (hd : ∀ r, ∀ l : ↥(P r), l.val ∣ N r)
      (σ : ∀ r, (L r ≃ₐ[K] L r) →* CoordinateAut (Wrd k) (N r))
      (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (Wrd k → ZMod l.val))
      [∀ r, ∀ l : ↥(P r), Fintype (B r l →ₗ[ZMod l.val] W r l)]
      (h : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)),
      (∀ᶠ r in atTop, Nonempty (ActualColumnImage I k e₀ (P r) (hd r) (σ r))) →
      (∀ᶠ r in atTop, ∀ (haux : q r ∣ N r)
          (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
          Nonempty (NodeOrbitData e (P r) haux (hd r) (F r) (B r) (h r) (σ r)
            (Q484.Scales.count b r (j r)) (window b r (j r)) z
            ((degree b r (j r) : ℝ)^(-a)))) →
      Nonempty (CurveNodeModels e₀ e x initial k₀ b d j q P) := by
  intro F N W inst hd σ B maps h actual nodes
  refine ⟨{ a := a, ha := ha, K := K, L := L, B := B, h := h,
            ρ := fun r l => reduceRepresentation (hd r l) (σ r), models := ?_ }⟩
  intro F' N' W'
  filter_upwards [actual, nodes] with r hc hn
  intro _ haux hdv z
  exact ⟨σ r, fun l => rfl, hc, hn haux z⟩

end Q484.JointCrystal

