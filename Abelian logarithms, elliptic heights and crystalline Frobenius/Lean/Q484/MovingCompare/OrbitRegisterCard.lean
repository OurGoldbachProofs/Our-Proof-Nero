import Q484.Smooth.MultiJet

namespace Q484.MovingCompare
open Q484.Smooth
open scoped Classical

theorem orbit_jet_nonempty (d : ℕ) {J : ℕ} (hJ : 0 < J) : Nonempty (JetIndex d J) :=
  ⟨⟨fun _ => 0, by simpa [jetDegree] using hJ⟩⟩

set_option maxHeartbeats 1200000 in
theorem orbit_register_card {k r d N : ℕ} [NeZero N] {β G : Type} [Fintype β] [Fintype G]
    (idx : Fin r ≃ Fin k × β × Fin d) (hkr : k ≤ r)
    (g : G ≃ (Fin d → ZMod N)) (P₂ P₁ : Type) [Fintype P₂] [Fintype P₁]
    (J : ℕ) (hJ : 0 < J) (hP : Nonempty P₁) :
    ∃ H : ℕ, 0 < H ∧
      Nonempty ((((P₂ → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁) ≃ Fin H) ∧
      Nonempty (((Fin k → Fin N) × (((P₂ → ZMod N) ×
        ((Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N))) × P₁)) ≃ Fin H) ∧
      Nonempty (((Fin r → Fin N) × (((P₂ → ZMod N) ×
        (Fin k × β → JetIndex d J)) × P₁)) ≃ Fin H) := by
  let T := (Fin r → Fin N) × (((P₂ → ZMod N) × (Fin k × β → JetIndex d J)) × P₁)
  letI : Nonempty (JetIndex d J) := orbit_jet_nonempty d hJ
  letI : Nonempty P₁ := hP
  have hT : Nonempty T := by unfold T; infer_instance
  refine ⟨Fintype.card T, Fintype.card_pos_iff.mpr hT, ⟨Fintype.equivFinOfCardEq ?_⟩,
    ⟨Fintype.equivFinOfCardEq ?_⟩, ⟨Fintype.equivFin T⟩⟩
  · have hr : r = d * (k * Fintype.card β) := by
      have h := Fintype.card_congr idx
      simp only [Fintype.card_fin, Fintype.card_prod] at h
      rw [h]
      ring
    have hg : Fintype.card G = N^d := by
      simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using Fintype.card_congr g
    simp only [T, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, hg]
    rw [mul_pow, ← pow_mul, ← hr]
    ring
  · simp only [T, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have h : N^r = N^k * N^(r-k) := by rw [← pow_add, Nat.add_sub_of_le hkr]
    rw [h]
    ring

theorem orbit_register_width {k r : ℕ} (hkr : k ≤ r) (N : ℕ)
    (P W : Type) [Fintype P] [Fintype W] :
    Fintype.card (P × W) * N^r =
      Fintype.card (P × (W × (Fin (r-k) → Fin N))) * N^k := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [show N^r = N^k * N^(r-k) by rw [← pow_add, Nat.add_sub_of_le hkr]]
  ring

end Q484.MovingCompare
