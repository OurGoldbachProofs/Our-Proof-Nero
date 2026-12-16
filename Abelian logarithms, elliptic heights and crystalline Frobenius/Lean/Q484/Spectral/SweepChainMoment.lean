import Q484.Spectral.SweepCarry
import Q484.Spectral.SweepSelection

namespace Q484.Spectral
open Filter

/-- The counters record error nodes and complementary nodes. A check
increments neither. Only local matrix bounds enter the constructors. -/
inductive SweepChain (κ : Type) [Fintype κ] [DecidableEq κ] (ε : ℝ) :
    {Ω ι : Type} → [Fintype Ω] → [Fintype ι] →
    (Ω → Matrix ι κ ℂ) → ℕ → ℕ → Prop where
  | start : SweepChain κ ε (fun _ : Unit => (1 : Matrix κ κ ℂ)) 0 0
  | append {Ω ι α : Type} [Fintype Ω] [Fintype ι] [Fintype α] [DecidableEq α]
      {d : α → Type} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
      [Nonempty (∀ i, d i)] {W : Ω → Matrix (∀ i, d i) κ ℂ} {p q : ℕ}
      (prev : SweepChain κ ε W p q) (V : Matrix ι (∀ i, d i) ℂ)
      (a b : ℕ) (kind : a + b ≤ 1)
      (localBound : frobeniusSq V / (Fintype.card (∀ i, d i) : ℝ) ≤
        (ε ^ a * (1 + ε) ^ b) ^ 2) :
      SweepChain κ ε (sweepAppend V W) (p+a) (q+b)
  | carry {Ω ι α τ : Type} [Fintype Ω] [Fintype ι] [Fintype τ] [Fintype α] [DecidableEq α]
      {d : α → Type} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
      [Nonempty (∀ i, d i)] {W : Ω → Matrix ((∀ i, d i) × τ) κ ℂ} {p q : ℕ}
      (prev : SweepChain κ ε W p q) (V : Matrix ι (∀ i, d i) ℂ)
      (a b : ℕ) (kind : a + b ≤ 1)
      (localBound : frobeniusSq V / (Fintype.card (∀ i, d i) : ℝ) ≤
        (ε ^ a * (1 + ε) ^ b) ^ 2) :
      SweepChain κ ε (sweepCarry V W) (p+a) (q+b)
  | reindex {Ω ι ι' : Type} [Fintype Ω] [Fintype ι] [Fintype ι']
      {W : Ω → Matrix ι κ ℂ} {p q : ℕ} (prev : SweepChain κ ε W p q)
      (e : ι' ≃ ι) :
      SweepChain κ ε (fun w => (W w).submatrix e id) p q

variable {κ Ω ι : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω] [Fintype ι]
    {ε : ℝ}

theorem SweepChain.energy {W : Ω → Matrix ι κ ℂ} {p q : ℕ}
    (h : SweepChain κ ε W p q) :
    ∃ m, sweepMoment W m ∧ m ≤ (Fintype.card κ : ℝ) * (ε ^ p * (1+ε) ^ q) ^ 2 := by
  induction h with
  | start => exact ⟨_, sweepMoment.one κ, by simp⟩
  | append prev V a b kind localBound ih =>
    obtain ⟨m, hm, hb⟩ := ih
    refine ⟨_, hm.step V, ?_⟩
    have hn : 0 ≤ frobeniusSq V := by unfold frobeniusSq; positivity
    refine (mul_le_mul hb localBound (div_nonneg hn (by positivity)) (by positivity)).trans ?_
    rw [pow_add, pow_add]
    exact le_of_eq (by ring)
  | carry prev V a b kind localBound ih =>
    obtain ⟨m, hm, hb⟩ := ih
    refine ⟨_, hm.carry V, ?_⟩
    have hn : 0 ≤ frobeniusSq V := by unfold frobeniusSq; positivity
    refine (mul_le_mul hb localBound (div_nonneg hn (by positivity)) (by positivity)).trans ?_
    rw [pow_add, pow_add]
    exact le_of_eq (by ring)
  | @reindex Ω ι ι' _ _ _ W p q prev e ih =>
    obtain ⟨m, hm, hb⟩ := ih
    refine ⟨m, ?_, hb⟩
    unfold sweepMoment at *
    refine Eq.trans (Finset.sum_congr rfl ?_) hm
    intro w _
    unfold frobeniusSq
    exact Finset.sum_congr rfl (fun j _ => e.sum_comp (fun i => ‖W w i j‖ ^ 2))

theorem SweepChain.bound {W : Ω → Matrix ι κ ℂ} {p q : ℕ}
    (h : SweepChain κ ε W p q) {A : ℝ} (ha : (Fintype.card κ : ℝ) ≤ 2 ^ A) :
    ∑ w, frobeniusSq (W w) ≤ (Fintype.card Ω : ℝ) *
      ((2 : ℝ) ^ (A/2) * ε ^ p * (1+ε) ^ q) ^ 2 := by
  obtain ⟨m, hm, hb⟩ := h.energy
  unfold sweepMoment at hm
  rw [hm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine hb.trans ((mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans ?_)
  have hh : ((2 : ℝ) ^ (A/2)) ^ 2 = (2 : ℝ) ^ A := by
    rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show A/2+A/2=A by ring]
  rw [mul_assoc ((2 : ℝ) ^ (A/2)), mul_pow ((2 : ℝ) ^ (A/2)), hh]

variable [Nonempty Ω]

theorem sweepChainSelection (ε l C K : ℝ) (he : 0 ≤ ε)
    (hr : (2 : ℝ) ^ (-l) * (1 + 3 * ε) < 1) :
    ∀ᶠ R : ℕ in atTop, ∀ (N : ℕ) (A : ℝ), A ≤ C * N →
      (Fintype.card κ : ℝ) ≤ 2 ^ A →
      ∀ (V : Finset (Fin (R * N)) → Ω → Matrix ι κ ℂ),
      (∀ e, SweepChain κ ε (V e) e.card (R*N-e.card)) →
      ∃ w, ∀ i j, ‖sweepTail l V w i j‖ ≤ (2 : ℝ) ^ (-K * N) := by
  filter_upwards [sweepSelection_decay (Ω := Ω) (ι := ι) (κ := κ) ε l C K he hr]
    with R hR
  intro N A hA ha V hV
  exact hR N A hA V (fun e _ => (hV e).bound ha)

end Q484.Spectral
