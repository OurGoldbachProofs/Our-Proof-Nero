import Q484.Smooth.WholeWord

namespace Q484.MovingCompare
open Q484.Smooth Q484.Compression
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {H n N l J : ℕ} [NeZero N] {Λ F₀ X K Ξ : Type}
    [Field K] [Algebra ℚ K] [Fintype X] [DecidableEq X]
    [Fintype Λ] [DecidableEq Λ] [Fintype F₀] [DecidableEq F₀]

structure WordMain (τ : K →ₐ[ℚ] ℂ) (e : X ≃ Fin H × (Fin J × Λ))
    (f : (Fin n → Fin N) ↪ F₀) (A : Matrix (Fin J × Λ) F₀ ℂ)
    (D : Matrix F₀ (Fin J × Λ) ℂ) (x : ℝ) (Z : Ξ → Matrix X X K)
    (digits : Fin (n*l) × Bool → ℤ → List Ξ) (δ ρ : ℝ) where
  a : Λ → (Fin n → ℤ) →+ ℂ
  b : (Fin n → ℤ) →+ ℂ
  hA : ∀ y i, A y (f i) = fullColumn J a b (fun r => (i r).val) y
  P : Ξ → Matrix X X ℂ
  L : Ξ → Matrix X X ℂ
  ε : Ξ → Matrix X X ℂ
  B : ℝ
  η : ℝ
  hB : 1 ≤ B
  hη : 0 ≤ η
  split : ∀ t j, |j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∀ c ∈ digits t j,
    (Z c).map τ.toRingHom = P c + L c + ε c ∧
    ∀ i k, ‖P c i k‖ ≤ B ∧ ‖P c i k + ε c i k‖ ≤ B ∧ ‖ε c i k‖ ≤ η
  r : ℕ
  hr : ∀ t j, |j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
    (distinguishedLift e (fullAction J a b (Pi.single (gridActive t) j)) -
      ((digits t j).map P).prod).rank * N ≤ r
  hrank : ∀ t j, |j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
    ((H * (Fintype.card (Fin n → Fin N) * j.natAbs +
      (Fintype.card (Fin J × Λ) - Fintype.card (Fin n → Fin N)) * N) +
      r + ((digits t j).map fun c => (L c).rank).sum * N : ℕ) : ℝ) ≤ ρ * N
  herror : ∀ t j, |j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
    (Fintype.card X : ℝ)^(digits t j).length * ((digits t j).length + 1 : ℕ) *
      B^(digits t j).length * η ≤ δ

theorem WordMain.model {τ : K →ₐ[ℚ] ℂ} {e : X ≃ Fin H × (Fin J × Λ)}
    {f : (Fin n → Fin N) ↪ F₀} {A : Matrix (Fin J × Λ) F₀ ℂ}
    {D : Matrix F₀ (Fin J × Λ) ℂ} {x : ℝ} {Z : Ξ → Matrix X X K}
    {digits : Fin (n*l) × Bool → ℤ → List Ξ} {δ ρ : ℝ}
    (v : WordMain τ e f A D x Z digits δ ρ) (hda : D*A = 1) :
    ∃ E : Fin (n*l) × Bool → ℤ → Matrix X X ℂ,
      (∀ t j, |j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
        ((distinguishedLift e (fullWaveTerm f A D t j) - E t j).rank : ℝ) ≤ ρ) ∧
      ∀ t j, |j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
        ∀ i k, ‖E t j i k - τ (((digits t j).map Z).prod i k)‖ ≤ δ := by
  classical
  have h (t : Fin (n*l) × Bool) (j : ℤ) :
      ∃ M : Matrix X X ℂ, |j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
        ((distinguishedLift e (fullWaveTerm f A D t j) - M).rank : ℝ) ≤ ρ ∧
        ∀ i k, ‖M i k - τ (((digits t j).map Z).prod i k)‖ ≤ δ := by
    by_cases hj : |j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊
    · let w := digits t j
      have splitAt (c : {c // c ∈ w}) := v.split t j hj c.val c.property
      have wh := wholeWord e f A D hda v.a v.b v.hA t j τ.toRingHom
        (fun c : {c // c ∈ w} => Z c.val) (fun c => v.P c.val)
        (fun c => v.L c.val) (fun c => v.ε c.val) w.attach v.B v.η v.hB v.hη
        (fun c => (splitAt c).1) (fun c i k => ((splitAt c).2 i k).1)
        (fun c i k => ((splitAt c).2 i k).2.1) (fun c i k => ((splitAt c).2 i k).2.2)
        v.r (by rw [List.attach_map_val]; exact v.hr t j hj)
      have aux (g : Ξ → ℕ) :
          w.attach.map (fun c => g c.val) = w.map g := by rw [List.attach_map_val]
      have ranks : w.attach.map (fun c => (v.L c.val).rank) = w.map (fun c => (v.L c).rank) :=
        aux (fun c => (v.L c).rank)
      rw [ranks, List.attach_map_val, List.length_attach] at wh
      obtain ⟨M,hM,herr⟩ := wh
      refine ⟨M,fun _ => ⟨?_,fun i k => (herr i k).trans (v.herror t j hj)⟩⟩
      have hn : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
      apply le_of_mul_le_mul_right _ hn
      rw [← Nat.cast_mul]
      exact (Nat.cast_le.mpr hM).trans (v.hrank t j hj)
    · exact ⟨0, fun h' => (hj h').elim⟩
  choose E hE using h
  exact ⟨E,fun t j hj => (hE t j hj).1,fun t j hj => (hE t j hj).2⟩

end
end Q484.MovingCompare
