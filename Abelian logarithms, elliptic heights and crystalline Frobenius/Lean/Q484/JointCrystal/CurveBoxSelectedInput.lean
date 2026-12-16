import Q484.Upper.BoxResolution
import Q484.JointCrystal.CurveBoxTargets
namespace Q484.JointCrystal
open Q484.Upper Q484.Height Q484.Crystal Q484.General
open Q484.Main (sampledIndex)
open Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

theorem curveBoxSelectedInput {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d k : ℕ}
    (h : Fin d ≃ Col I (PairIndex I))
    (u v₀ : Matrix (Fin 2) (Fin 2) ℂ) (hu : u.det ≠ 0) (hv : v₀.det ≠ 0)
    (mark : MarkIndex I (PairIndex I) → ℂ) (cross : Cross I (PairIndex I) ℂ)
    {e : Fin k → Col I (PairIndex I)}
    {initial : Set ((Fin k → Col I (PairIndex I)) → ℤ)}
    {p b c : ℕ} {j q : ℕ → ℕ} {pool : ℕ → Finset ℕ} (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, DenseSelectedAt e (tensorPower k (rawFrame u v₀ mark))
      initial k p b c r (j r) (q r) (pool r))
    (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a) (C z : ℝ) (d₀ : ℕ)
    (hz : 2*((k:ℝ)+65) ≤ z) (hz' : ((d₀+10:ℕ):ℝ) ≤ 10*z) :
    ∀ᶠ r in atTop,
      let F := stageSystem (tensorPower k (rawFrame u v₀ mark)) initial c (level b c) (cutoff b) r (j r)
      let P := pool r
      let m := sampledIndex F P (q r)
      let D := degree b r (j r)
      let N := m^k
      let R := smoothR m
      let β := Fin ⌈X m^3⌉₊
      let J := jetOrder m
      let J₀ := m*⌈R⌉₊^(k+65)
      let side := ⌊(m:ℝ)*(D:ℝ)^(2*a)*R^C⌋₊
      let Wmax := (2:ℝ)^((m:ℝ)*R^((d₀+10:ℕ):ℝ))
      let tol := (2:ℝ)^(-3*precision a m D)
      let M := fun _ : Fin k => curveBoxBasis h u v₀ mark cross
      let direction := pureCoordinates k (jetDirection I (PairIndex I) ℂ ∘ h)
      ∀ {w : ℕ} (A : Matrix (Fin k → Col I (PairIndex I)) (Fin w) ℤ)
        (B : Matrix (Fin w) (Fin k → Col I (PairIndex I)) ℤ),
      0 < w → w ≤ c → B * A = 1 → (∀ i y, |A y i| ≤ (2:ℤ)^Scales.count b r (j r)) →
      equationSpace ℚ F = Submodule.span ℚ (Set.range fun i => fun y => (A y i : ℚ)) →
      ∀ (enum : Fin c ≃ (Fin k → Col I (PairIndex I))),
      ∀ [NeZero N] {T G K : Type} [Group G] [Fintype G] [DecidableEq G]
        [Field K] [NumberField K] {k₃ : ℕ}
        (P₀ : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
        [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)],
      let full := collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)
      let X₀ := Subtype P₀ × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
      let Ξ := T × ((Fin k → ℤ) ⊕ Finset (Fin k))
      (Fintype.card X₀ : ℝ) ≤ 2^((auxU k m:ℝ)/2) →
      ∀ (t₀ : T) (Z : Ξ → Matrix X₀ X₀ K) (ψ : K →+* ℂ)
        (Sg : AddSubgroup ((Fin k → Col I (PairIndex I)) → ZMod N)),
      BoxStageInput (k := k₃) (m := m) (J := J) (J₀ := J₀) (G := G)
        (Equiv.arrowCongr (Equiv.refl (Fin k)) h) Sg P₀ ψ M direction side ⌈R⌉₊ tol Z Wmax →
      Sg.index = m → ∀ {r₀ : ℕ}, FrequencyBudget Sg (Q484.Criterion.ColumnMap N A).range r₀ →
      BoxResolution (k := k₃) (m := m) (J := J) (J₀ := J₀) (G := G)
        Sg P₀ ψ tol Z A enum D a C (10*z) R := by
  let U := curveBoxBasis h u v₀ mark cross
  let v := fun p : Fin d × Fin d => max ‖U p.1 p.2‖ ‖U⁻¹ p.1 p.2‖
  obtain ⟨B₀,hB₀⟩ := (Set.finite_range v).bddAbove
  have hU (i j : Fin d) : v (i,j) ≤ max 1 B₀ :=
    (hB₀ (Set.mem_range_self (i,j))).trans (le_max_right _ _)
  have hd : 0 < d := Fin.pos (h.symm .scalar)
  have scale := curveBoxScales hb hs
  have envelope := towerEnvelope scale hk hd ha C z hz
    (fun _ => U) (fun _ => U⁻¹)
    (pureCoordinates k (jetDirection I (PairIndex I) ℂ ∘ h)) (max 1 B₀) (le_max_left _ _)
    (fun _ i j => (le_max_left _ _).trans (hU i j))
    (fun _ i j => (le_max_right _ _).trans (hU i j))
  filter_upwards [curveBoxTargets h u v₀ mark cross hb hs ha,envelope] with r ht he
  intro F P m D N R β J J₀ side Wmax tol M direction w A B hw hw' hBA hA hQ enum
    hn T G K _ _ _ _ _ k₃ P₀ _ _ full X₀ Ξ hsize t₀ Z ψ Sg model hi r₀ hf
  have env := he _ hsize
  have hr : 1 ≤ R := by linarith only [show 12 ≤ R from env.hR₀]
  have hW : Wmax ≤ (2:ℝ)^((m:ℝ)*R^(10*z)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr hz') (Nat.cast_nonneg _))
  exact model t₀ A B enum hBA hi hf hw rfl (fun _ => U⁻¹)
    (fun _ => Matrix.nonsing_inv_mul _ (curveBoxBasis_unit h u v₀ mark cross hu hv))
    a C (10*z) R (2^(R^z)) (ht A B hw' hBA hA hQ enum) env hW
end Q484.JointCrystal



