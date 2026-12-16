import Q484.JointCrystal.CurveStableColumn
import Q484.JointCrystal.CurveNodeModels

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Upper Q484.Criterion
open Q484.General Q484.Scales Filter
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {k : ℕ}
local notation "Wrd" => FrameWord I (PairIndex I)

theorem CurveNodeModels.tests {e₀ : ℤ} {e : Wrd k} {x : Wrd k → ℂ}
    {initial : Set (Wrd k → ℤ)} {k₀ p b d : ℕ} {j q : ℕ → ℕ} {P : ℕ → Finset ℕ}
    (C : CurveNodeModels e₀ e x initial k₀ b d j q P)
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e x initial k₀ p b d r (j r) (q r) (P r))
    (R T : ℕ) (hd : d = Fintype.card (Wrd k))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, let y := window b r (j r); P r ⊆ Q484.Main.primeWindowSet y ∧
      δ * ((Q484.Main.primeWindowSet y).card : ℝ) ≤ ((P r).card : ℝ))
    (hb : 0 < b) :
    ∀ᶠ r in atTop, ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
      R * prevBits b r (j r) + T < S.card ∧
      curveTests (fun a : PairIndex I => a.val.1) (fun a => a.val.2) e₀ k
        (stageSystem x initial d (level b d) (cutoff b) r (j r)) S := by
  cases C with
  | mk a ha K L B h ρ models =>
    exact curve_tests_selected (K := K) (L := L) e₀ sel R T hd hδ hδ1 hp hb a ha B h ρ models

end Q484.JointCrystal


