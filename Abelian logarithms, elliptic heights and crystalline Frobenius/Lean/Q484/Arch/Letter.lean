import Q484.Arch.GridEvaluation
import Q484.Arch.Localization

namespace Q484.Arch

/-- Simultaneous letter interface. The ideal matrix may use any column
permutation. Only its entries on the good columns are needed. -/
theorem letter_decomposition {F I Y : Type*} [Field F] [Fintype I] [Fintype Y]
    [DecidableEq Y] {d : ℕ} (S : Finset (Fin d → ℕ))
    (e : Y ≃ I × ↥S) (bad : Finset I) (τ : F →+* ℂ)
    (Z : Matrix Y Y F) (P : Matrix Y Y ℂ) {B δ : ℝ} (hδ : 0 ≤ δ)
    (hp : ∀ y x, ‖P y x‖ ≤ B)
    (hgood : ∀ x, (e x).1 ∉ bad → ∀ y, ‖τ (Z y x) - P y x‖ ≤ δ) :
    ∃ L E : Matrix Y Y ℂ, Z.map τ = P + L + E ∧
      L.rank ≤ bad.card * S.card ∧ (∀ y x, ‖E y x‖ ≤ δ) ∧
      ∀ y x, ‖P y x + E y x‖ ≤ B + δ := by
  classical
  let C := (bad ×ˢ (Finset.univ (α := ↥S))).map e.symm.toEmbedding
  let E : Matrix Y Y ℂ := Matrix.of fun y x =>
    if (e x).1 ∈ bad then 0 else τ (Z y x) - P y x
  have hE (y x : Y) : ‖E y x‖ ≤ δ := by
    by_cases hx : (e x).1 ∈ bad
    · simpa [E, hx] using hδ
    · simpa [E, hx] using hgood x hx y
  refine ⟨Z.map τ - E - P, E, by abel, ?_, hE, fun y x =>
    (norm_add_le _ _).trans (add_le_add (hp y x) (hE y x))⟩
  have hc : C.card = bad.card * S.card := by
    simp [C]
  rw [← hc]
  apply Q484.Local.offBox_rank
  intro x hx y
  have hn : (e x).1 ∉ bad := by
    intro h
    apply hx
    exact Finset.mem_map.mpr ⟨e x, Finset.mem_product.mpr
      ⟨h, Finset.mem_univ _⟩, e.symm_apply_apply x⟩
  simp [E, hn] <;> abel

end Q484.Arch
