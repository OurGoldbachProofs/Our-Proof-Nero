import Q484.Upper.Ideal
import Q484.Spectral.PlaneIdentityBounds

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Real
open scoped Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem plane_log_budget {s d L U : ℕ} (hd : 0 < d)
    (hdl : d ≤ 2^L) (hnl : 3*s+2*L ≤ 2*U) :
    3 * (s : ℝ) + 2 * (log d / log 2) ≤ 2 * (U : ℝ) := by
  have h : log (d : ℝ) ≤ log ((2 : ℝ)^L) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hdl)
  rw [Real.log_pow] at h
  have h' := (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr h
  have hn : 3 * (s : ℝ) + 2 * (L : ℝ) ≤ 2 * (U : ℝ) := by exact_mod_cast hnl
  linarith only [h',hn]

theorem plane_size_scalar {s d t : ℕ} {U w : ℝ}
    (hu : 8 ≤ U) (ht : (t : ℝ) ≤ U^100) (hw : 0 ≤ w)
    (hbudget : 3 * (s : ℝ) + 2 * (log d / log 2) ≤ 2 * U)
    (hupper : w ≤ U / 4 * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))) :
    let A := (1 : ℝ) * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))
    0 ≤ w + A ∧ w + A ≤ U^102 := by
  intro A
  have hu0 : 0 < U := by linarith
  have hA : 0 ≤ A := by
    unfold A
    rw [one_mul]
    exact nonneg_of_mul_nonneg_right (hw.trans hupper) (by positivity : 0 < U / 4)
  have hA' : A ≤ 2 * U^101 := by
    unfold A
    rw [one_mul]
    refine (mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg (α := ℝ) t)).trans ?_
    refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2 * U)).trans ?_
    rw [show (101 : ℕ) = 100+1 by decide, pow_succ]; exact le_of_eq (by ring)
  have h1 : w ≤ U / 4 * A := by simpa only [A,one_mul] using hupper
  have h2 : U^102 = U^101 * U := pow_succ _ 101
  refine ⟨add_nonneg hw hA, ?_⟩
  linarith only [h1,hA',h2,mul_le_mul_of_nonneg_left hA' (show 0 ≤ U / 4 by positivity),
    mul_le_mul_of_nonneg_left (show 4 ≤ U by linarith only [hu]) (show 0 ≤ U^101 by positivity)]

theorem plane_size_of_ideal {s d t : ℕ} {Ω : Type} {φ : Ω → SiteTensor s d t → ℝ}
    {a U : ℝ} {x : ℕ → ℝ} (I : IdealEdges φ a U x)
    (ha : 0 < a) (hd : 0 < d) (hu : 8 ≤ U) (ht : (t : ℝ) ≤ U^100)
    (hbudget : 3 * (s : ℝ) + 2 * (log d / log 2) ≤ 2 * U)
    (hupper : planeValue φ a (identityPower s d t) ≤
      U / 4 * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))) :
    let w := planeValue φ a (identityPower s d t)
    let A := (1 : ℝ) * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))
    0 ≤ w + A ∧ w + A ≤ U^102 := by
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast (show 1 ≤ d from hd))
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  refine plane_size_scalar hu ht (le_trans ?_ (I.bound ha)) hbudget hupper
  apply mul_nonneg (Nat.cast_nonneg _)
  apply add_nonneg _ (div_nonneg hl h2.le)
  exact Finset.sum_nonneg fun i _ => by unfold idealStation; positivity

noncomputable section
local instance (priority := high) chainClassicalDecEq (s : ℕ) : DecidableEq (ChainSites s) := Classical.typeDecidableEq _

theorem plane_size {s d t : ℕ} {Ω : Type} [Nonempty Ω]
    (φ : Ω → ((∀ i, siteBasis s d t i) → ℂ) → ℝ)
    (ψ : Ω → ((∀ i, (∀ j, siteBasis s d t j) × siteBasis s d t i) → ℂ) → ℝ)
    (u : Ω → ((ChainSites s → Unit) → ℂ) → ℝ)
    (mono : ∀ ω (A : ∀ i, Matrix (siteBasis s d t i) ((∀ j, siteBasis s d t j) × siteBasis s d t i) ℂ) V,
      φ ω (contractSites A V) ≤ ψ ω V)
    (add : ∀ ω V, ψ ω (blockTensor V) = ∑ j, φ ω (V j))
    (embed : ∀ ω (A : ∀ i, Matrix (siteBasis s d t i) Unit ℂ) V,
      φ ω (contractSites A V) ≤ u ω V)
    (restrict : ∀ ω (A : ∀ i, Matrix Unit (siteBasis s d t i) ℂ) V,
      u ω (contractSites A V) ≤ φ ω V)
    (unit : ∀ ω (c : ℂ), c ≠ 0 → u ω (fun _ => c) = 1)
    (a : ℝ) (ha : 0 < a) (hd : 0 < d)
    {x : ℕ → ℝ} {U : ℝ} (I : IdealEdges φ a U x)
    (hu : 8 ≤ U) (ht : (t : ℝ) ≤ U^100) (haU : a ≤ U / 4)
    (hbudget : 3 * (s : ℝ) + 2 * (log d / log 2) ≤ 2 * U) :
    let w := planeValue φ a (identityPower s d t)
    let A := (1 : ℝ) * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))
    0 ≤ w + A ∧ w + A ≤ U^102 := by
  have hn := groupedIdentityNonzero (s := s) (t := t) hd
  have hupper : planeValue φ a (identityPower s d t) ≤
      a * (log (Fintype.card (ChainEntries s d t)) / log 2) := by
    unfold planeValue
    apply ciSup_le
    intro ω
    apply mul_le_mul_of_nonneg_left _ ha.le
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    have h1 := ordinary_one_le (S := ChainSites s) (d := siteBasis s d t) _ hn (φ ω) (u ω) (restrict ω) (unit ω)
    apply Real.log_le_log (zero_lt_one.trans_le h1)
    rw [Fintype.card_congr (groupLegs s d t)]
    exact spectrum_card_bound (S := ChainSites s) (d := siteBasis s d t) (.inl 0) _ (φ ω) (ψ ω) (u ω) (mono ω) (add ω)
      (embed ω) (unit ω 1 one_ne_zero)
  rw [log_chainEntries s d t hd] at hupper
  refine plane_size_of_ideal I ha hd hu ht hbudget (hupper.trans ?_)
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast (show 1 ≤ d from hd))
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  exact mul_le_mul_of_nonneg_right haU (by positivity)

end
end Q484.MovingCompare
