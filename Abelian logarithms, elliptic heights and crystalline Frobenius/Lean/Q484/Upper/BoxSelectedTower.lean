import Q484.Upper.BoxSelectedInput
import Q484.Stopping.TargetTowerCard
import Q484.FourierCut.GridShiftPhase
namespace Q484.Upper
open Q484.Main Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

theorem boxSelectedTower {n d : ℕ}
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n)) {V : Type} [AddCommGroup V] [Module ℂ V]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
    {k p b c : ℕ} {j q : ℕ → ℕ} (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, SelectedAt k (2 * Real.pi * Complex.I)
      (scaledPeriod period t (2 * Real.pi * Complex.I)) (t mark) p b c r (j r) (q r))
    (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a) (C z : ℝ) (d₀ : ℕ)
    (hz : 2*((k:ℝ)+65) ≤ z) (hz' : ((d₀+10:ℕ):ℝ) ≤ 10*z) :
    ∀ᶠ r in atTop,
      let τ := 2 * Real.pi * Complex.I
      let F := stageSystem k τ (scaledPeriod period t τ) (t mark) c (level b c) (cutoff b) r (j r)
      let P := primeWindowSet (window b r (j r))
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
      let M := fun _ : Fin k => shiftBasisMatrix h period t mark
      let direction := pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter h)
      ∀ {w : ℕ} (A : Matrix (Fin k → Letter (Fin n)) (Fin w) ℤ)
        (B : Matrix (Fin w) (Fin k → Letter (Fin n)) ℤ),
      0 < w → w ≤ c → B * A = 1 → (∀ i y, |A y i| ≤ (2:ℤ)^Scales.count b r (j r)) →
      equationSpace ℚ F = Submodule.span ℚ (Set.range fun i => fun y => (A y i : ℚ)) →
      ∀ (enum : Fin c ≃ (Fin k → Letter (Fin n))),
      ∀ [NeZero N] {T K : Type}
        [Field K] [NumberField K] {k₃ : ℕ}
        (P₀ : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
        [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)],
      let G := Multiplicative (FullGrid (Fin n) N)
      let full := collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)
      let X₀ := Subtype P₀ × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
      let Ξ := T × ((Fin k → ℤ) ⊕ Finset (Fin k))
      ∀ (t₀ : T) (Z : Ξ → Matrix X₀ X₀ K) (ψ : K →+* ℂ)
        (Sg : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N)),
      BoxStageInput (k := k₃) (m := m) (J := J) (J₀ := J₀) (G := G)
        (targetWord k h) Sg P₀ ψ M direction side ⌈R⌉₊ tol Z Wmax →
      Sg.index = m → ∀ {r₀ : ℕ}, FrequencyBudget Sg (Q484.Criterion.ColumnMap N A).range r₀ →
      BoxResolution (k := k₃) (m := m) (J := J) (J₀ := J₀) (G := G)
        Sg P₀ ψ tol Z A enum D a C (10*z) R := by
  have scale := (selected_scales hb hs).1
  filter_upwards [boxSelectedInput h period t mark hb hs hk ha C z d₀ hz hz',
    target_tower_card scale hk d] with r run size
  intro τ F P m D N R β J J₀ side Wmax tol M direction w A B hw hw' hBA hA hQ enum
    hn T K _ _ k₃ P₀ _ _ G full X₀ Ξ t₀ Z ψ Sg model hi r₀ hf
  have hg : Fintype.card G ≤ N^d := by
    have he : G ≃ (Fin d → ZMod N) :=
      (shiftQ h N).toEquiv.trans Multiplicative.toAdd
    rw [Fintype.card_congr he, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact run A B hw hw' hBA hA hQ enum (G := G) (k₃ := k₃) P₀
    (size G hg P₀) t₀ Z ψ Sg model hi hf
end Q484.Upper

