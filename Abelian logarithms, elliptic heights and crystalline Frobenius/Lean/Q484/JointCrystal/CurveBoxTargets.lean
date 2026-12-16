import Q484.JointCrystal.CurveBoxCoefficients
import Q484.JointCrystal.CurveBoxBasis
import Q484.Crystal.TensorLift

namespace Q484.JointCrystal
open Q484.Main (sampledIndex)
open Q484.General Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open Q484.Upper Q484.Height Q484.Crystal
open scoped Classical
set_option maxHeartbeats 3000000

variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d k : ℕ}
    (h : Fin d ≃ Col I (PairIndex I)) (U B : Matrix (Fin 2) (Fin 2) ℂ)
    (mark : MarkIndex I (PairIndex I) → ℂ) (c : Cross I (PairIndex I) ℂ)
local notation "W" => (Fin k → Col I (PairIndex I))

theorem curveBoxSample (g : Fin k → Fin d) :
    globalFullTransform (fun _ : Fin k => curveBoxBasis h U B mark c)
      (pureCoordinates k (Q484.JointCrystal.jetDirection I (PairIndex I) ℂ ∘ h)) g =
      tensorPower k (rawFrame U B mark) (Equiv.arrowCongr (Equiv.refl (Fin k)) h g) := by
  rw [curveBoxBasis_transform]
  rfl

theorem curveBoxTargets {e : W} {initial : Set (W → ℤ)}
    {k₀ p b d₀ : ℕ} {j q : ℕ → ℕ} {pool : ℕ → Finset ℕ} (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, DenseSelectedAt e (tensorPower k (rawFrame U B mark))
      initial k₀ p b d₀ r (j r) (q r) (pool r)) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r in atTop,
      let F := stageSystem (tensorPower k (rawFrame U B mark)) initial d₀ (level b d₀)
        (cutoff b) r (j r)
      let m := sampledIndex F (pool r) (q r)
      let D := degree b r (j r)
      let target := globalFullTransform (fun _ : Fin k => curveBoxBasis h U B mark c)
        (pureCoordinates k (Q484.JointCrystal.jetDirection I (PairIndex I) ℂ ∘ h))
      ∀ {w : ℕ} (A : Matrix W (Fin w) ℤ) (C : Matrix (Fin w) W ℤ),
      w ≤ d₀ → C * A = 1 → (∀ i y, |A y i| ≤ (2:ℤ)^Scales.count b r (j r)) →
      equationSpace ℚ F = Submodule.span ℚ (Set.range fun i => fun y => (A y i : ℚ)) →
      ∀ (enum : Fin d₀ ≃ W),
      GridTargets m D a (Equiv.arrowCongr (Equiv.refl (Fin k)) h) target A enum := by
  have scale := curveBoxScales hb hs
  filter_upwards [curveBox_side k hb hs a, curveBox_coefficients hb hs a,
    scale.m_top.eventually (frequencyPackage k (d₀+1)), target_tolerance scale ha 0 le_rfl,
    scale.D_top.eventually (eventually_ge_atTop 1)] with r side coeff size tol hD
  intro F m D target w A C hw hCA hA hQ enum
  obtain ⟨u,hu,ht⟩ := coeff A C hw hCA hA hQ
  obtain ⟨hA',hsides⟩ := side A hA
  unfold GridTargets
  intro ε A₀ q₀
  refine ⟨side_multiplier_pos (fun i => integral_side_norm_ge_one _ ?_)
    (by exact_mod_cast (show 1 ≤ D from hD)) (by positivity) (by norm_num),u,?_⟩
  · intro he
    have hi : (C*A) i i = 1 := by rw [hCA, Matrix.one_apply_eq]
    have hzero (y) : A y i = 0 := by
      obtain ⟨j,rfl⟩ := enum.surjective y
      exact congrFun he j
    simp [Matrix.mul_apply,hzero] at hi
  intro N _ _ hN G _ _ S T hi d' a₁ σ _ _ full
  obtain ⟨hq,htile⟩ := hsides enum
  have hp : m ≤ m^(d₀+1) := Nat.le_self_pow (by omega) _
  have hbound (g : Fin k → Fin d) (i : Fin w) : ‖(A₀ g i : ℂ)‖ ≤ 2^(m^2) :=
    hA' (Equiv.arrowCongr (Equiv.refl (Fin k)) h g) i
  refine size hN (hw.trans (Nat.le_succ _)) q₀ a₁ ((htile S T hi).trans hp)
    (fun i => (hq i).trans hp) full A₀ u target _ hbound hu tol.2.2.2 ?_
  intro g
  dsimp only [target]
  rw [curveBoxSample]
  exact ht (Equiv.arrowCongr (Equiv.refl (Fin k)) h g)

end Q484.JointCrystal
