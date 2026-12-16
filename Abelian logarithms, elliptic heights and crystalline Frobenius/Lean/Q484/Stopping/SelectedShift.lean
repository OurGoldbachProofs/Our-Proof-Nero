import Q484.Stopping.TargetShift
import Q484.Stopping.TargetDecay

namespace Q484.Stopping
open Q484.Smooth Q484.Scales Filter
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096

theorem selected_shift {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 2 ≤ k)
    {a : ℝ} (ha : 0 ≤ a) (T C : ℝ) {d₀ : ℕ} (hd : 3 ≤ d₀)
    (hT : 0 < a ∨ T ≤ d₀) :
    ∀ᶠ i in atTop,
    let R := Fin k × Fin ⌈(X (m i))^3⌉₊
    let N := m i ^ k
    let x := smoothR (m i)
    let M := ⌈precision a (m i) (D i) * x ^ ((d₀+1:ℕ):ℝ)⌉₊
    let ε := (1 / 2 : ℝ) ^ (M / 4)
    ∀ (Λ A G W : Type) [Fintype Λ] [Fintype A] [Fintype G] [Fintype W]
      [DecidableEq G] [DecidableEq Λ] [DecidableEq A]
      {K : Type} [Field K] {d J bad : ℕ},
    (W × (Fin k → Fin N) ≃ (R → JetIndex d J × G)) →
    bad * ⌊x⌋₊^40 ≤ 2 * Fintype.card G →
    let s := Fintype.card Λ * (Fintype.card A * (Fintype.card R *
      (bad * (jetIndices d J).card) * Fintype.card (JetIndex d J × G) ^ (Fintype.card R - 1)))
    let edge := fun h => Fintype.card Λ * (Fintype.card A * (Fintype.card W * (N^(k-1)*h)))
    let X := Λ × ((A × (R → G)) × (R → JetIndex d J))
    let r₂ := s + edge (k*m i)
    (r₂:ℝ) / Fintype.card X ≤ (x^18)⁻¹ ∧
    ∀ (τ : K →+* ℂ) (u : Fin k → ℤ), (∀ j, (u j).natAbs ≤ m i) →
    ∀ (U : R → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
      (Z : R → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
      (H : ℝ), 0 ≤ H → H ≤ (m i:ℝ)*C →
    (∀ r i j, ‖Z r i j‖ ≤ Real.exp H) →
    (∀ r, ∃ L E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (U r).map τ = Z r + L + E ∧ L.rank ≤ bad * (jetIndices d J).card ∧
      ∀ i j, ‖E i j‖ ≤ ε) →
    ∀ P : Matrix X X ℂ,
      (globalBlocks (fun _ : Λ => globalShiftJoint A Z) - P).rank ≤ edge (∑ i, (u i).natAbs) →
      ∃ L E : Matrix X X ℂ, (globalBlocks (fun _ : Λ => globalShiftJointField A U)).map τ =
        P + L + E ∧ L.rank ≤ r₂ ∧
      ∀ y j, ‖E y j‖ ≤ (2:ℝ)^(-(m i:ℝ)*x^T) := by
  have hk' : 0 < k := by omega
  filter_upwards [target_rows scale hk', target_edge_scale scale hk,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 8),
    target_decay scale hk' ha T C hd hT] with i hr he hx decay
  intro R N x M ε Λ A G W _ _ _ _ _ _ _ K _ d J bad fr hb s edge X r₂
  obtain ⟨budget,run⟩ := target_shift (K:=K) Λ A R G W fr hx hb hr hk' he
  refine ⟨budget,?_⟩
  intro τ u hu U Z H hH hC hz localBound P hP
  obtain ⟨L,E,eq,hL,hE⟩ := run τ u hu U Z (Real.exp H) ε
    (Real.exp_pos _).le (by unfold ε; positivity) hz localBound P hP
  exact ⟨L,E,eq,hL,fun y j => (hE y j).trans (decay H hH hC)⟩

end Q484.Stopping
