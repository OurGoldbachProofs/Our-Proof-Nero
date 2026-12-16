import Q484.Compression.CosetConditionPoly

namespace Q484.Upper
open Q484.Compression Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : CosetInputs Ξ X D κ W k m J d₀ N full q)

theorem cosetDimension (hx : 0 < Fintype.card X) :
    letI := u.finH
    Fintype.card (AddChar u.H ℂ × Fin m) ≤ Fintype.card X ∧
    Fintype.card ((↥full → u.H × Fin m) × (JetIndex (fullᶜ).card J ×
      ((↥full → D) × (W × (Fin k → Fin N))))) = Fintype.card X := by
  letI := u.finH
  letI := u.finΛ
  letI := u.decΛ
  let X₀ := ((RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)
  let Y := JetIndex (fullᶜ).card J × ((↥full → D) × (W × (Fin k → Fin N)))
  have h₀ : Fintype.card X₀ = Fintype.card X := by
    have h := Matrix.rank_mul_le_left u.R u.C
    have h' := Matrix.rank_mul_le_left u.C u.R
    rw [u.hrc, Matrix.rank_one] at h
    rw [u.hcr, Matrix.rank_one] at h'
    exact le_antisymm (h.trans u.R.rank_le_card_width) (h'.trans u.C.rank_le_card_width)
  have hdim : Fintype.card ((↥full → u.H × Fin m) × Y) = Fintype.card X := by
    refine Eq.trans ?_ h₀
    unfold X₀ Y
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_congr u.e,
      Fintype.card_congr (retainedBoxEquiv full m J), mul_pow]
    ring
  refine ⟨?_, hdim⟩
  rw [Fintype.card_prod, AddChar.card_eq, ← Fintype.card_prod, ← hdim]
  obtain ⟨⟨_, y⟩⟩ := Fintype.card_pos_iff.mp (hx.trans_eq hdim.symm)
  exact Fintype.card_le_of_injective (fun x : u.H × Fin m => ((fun _ : ↥full => x), y))
    (fun _ _ h => congrFun (congrArg Prod.fst h) u.j₀)

theorem cosetBoundPoly {P : ℕ} {E : ℝ} (hP : 4 ≤ P) (hm : m ≤ P^2)
    (hf : full.card ≤ P) (hE : 10 ≤ E) (hb : u.L₀ ≤ 2^(P^4))
    (he : (2:ℝ)^(-(P:ℝ)^4)/3 ≤ u.ε)
    (ha : u.a₁ ≤ 2^(P^4)) (ha' : u.b₁ ≤ 2^(P^4))
    (hx : 0 < Fintype.card X) (hX : Fintype.card X ≤ 2^(P^4)) :
    u.bound ≤ (2:ℝ)^((P:ℝ)^E) := by
  obtain ⟨h₁,h₂⟩ := cosetDimension u hx
  exact u.bound_le_poly hP hm hf hE hb he ha ha' (h₁.trans hX) (h₂.le.trans hX)

end Q484.Upper
