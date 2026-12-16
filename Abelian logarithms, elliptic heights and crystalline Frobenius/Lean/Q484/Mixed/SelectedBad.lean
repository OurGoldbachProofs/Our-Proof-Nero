import Q484.Mixed.BadFraction
import Q484.Main.SelectedSequence
import Q484.Projection.Letter

namespace Q484.Mixed
open Q484.Main Q484.Stopping Q484.Scales Q484.Readout Filter
open scoped Classical

/-- The rank budget in Projection.section_letter and its tensor version
uses the number of exceptional labels times the size of the jet set. -/
theorem bad_jet_rank {X Y W : Type} [Fintype X] [Fintype Y]
    (bad : Finset X) (S : Finset W) (e : Y ≃ X × ↥S)
    (M : Matrix Y Y ℂ) (hr : M.rank ≤ bad.card * S.card)
    {A N : ℕ} (hb : A * bad.card * N ≤ Nat.card X) :
    A * M.rank * N ≤ Nat.card Y := by
  have hs : Nat.card ↥S = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Nat.card_congr e, Nat.card_prod, hs]
  calc
    _ ≤ A * (bad.card * S.card) * N :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)
    _ = A * bad.card * N * S.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hb

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m p B d : ℕ}
    {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ} {j q : ℕ → ℕ}

/-- Uniform in the exceptional set, hence in the place and the row shift.
The input cardinality inequality is precisely the one from bad_fraction. -/
theorem selected_bad (hm : 0 < m)
    (ht : Tendsto (fun r => stageSize d (level B d r) (j r)) atTop atTop)
    (h : ∀ᶠ r in atTop, SelectedAt m τ U v p B d r (j r) (q r)) (C A : ℕ) :
    ∀ᶠ r in atTop, let N := (sampledIndex
      (stageSystem m τ U v d (level B d) (cutoff B) r (j r))
      (primeWindowSet (window B r (j r))) (q r)) ^ m;
      ∀ {X : Type} [Fintype X] (bad : Finset X),
        bad.card * N^2 ≤ 2*C * Nat.card X →
        A * bad.card * N ≤ Nat.card X ∧
        ∀ {Y W : Type} [Fintype Y] (S : Finset W) (_ : Y ≃ X × ↥S)
          (M : Matrix Y Y ℂ), M.rank ≤ bad.card * S.card → A * M.rank * N ≤ Nat.card Y := by
  filter_upwards [h, ht.eventually (eventually_ge_atTop (A * (2*C)))] with r hr ht'
  intro N X _ bad hb
  obtain ⟨_, _, _, hlo, _, hpos, _⟩ := hr.sampling
  have hN : A * (2*C) ≤ N := ht'.trans (hlo.trans (Nat.le_self_pow hm.ne' _))
  have hbad : A * bad.card * N ≤ Nat.card X := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < N from hpos)
    calc
      _ = A * (bad.card * N^2) := by ring
      _ ≤ A * (2*C * Nat.card X) := Nat.mul_le_mul_left _ hb
      _ = Nat.card X * (A * (2*C)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hN
  exact ⟨hbad, fun S e M hrank => bad_jet_rank bad S e M hrank hbad⟩

end Q484.Mixed
