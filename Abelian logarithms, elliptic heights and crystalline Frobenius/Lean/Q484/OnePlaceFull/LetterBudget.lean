import Q484.CompareFull.GridAbsorb

namespace Q484.OnePlaceFull
open Q484.Scales Q484.CompareFull Filter Asymptotics

theorem letterBudget {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a)
    (b c : ℝ) (hbc : b+2 ≤ c) (v len : ℕ) :
    ∀ᶠ i in atTop,
      let U := auxU k (M i)
      let R := smoothR (M i)
      let P := (M i:ℝ)*(D i)^(2*a)
      let size := ⌊P*R^c⌋₊+1
      len ≤ U ∧ 0 ≤ P ∧
      (∀ m ℓ d₁ : ℕ, m*ℓ ≤ U → (d₁:ℝ) ≤ P*R^b →
        U^100*((m*ℓ+2)*(len*d₁)) < size) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = v →
        (Fintype.card (V → Fin size):ℝ) ≤ (2:ℝ)^(1*(U:ℝ)) := by
  filter_upwards [gridAbsorb hm hd hr hl hk ha (b+1) c (by linarith) v,
    ((U_top hk).comp hm).eventually (eventually_ge_atTop len),
    (smooth_top.comp hm).eventually (eventually_ge_atTop (len:ℝ)),
    hd.eventually (eventually_gt_atTop 0)] with i budget hlen hr₀ hd₀
  intro U R P size
  have hR : 0 < R := smoothR_pos _
  have hp : 0 ≤ P := by unfold P; positivity
  refine ⟨hlen,hp,?_,?_⟩
  · intro m ℓ d₁ hwidth hdeg
    apply budget.1 m ℓ (len*d₁) size hwidth
    · rw [Nat.cast_mul,Real.rpow_add hR,Real.rpow_one]
      calc
        _ ≤ R * (P*R^b) := mul_le_mul hr₀ hdeg (Nat.cast_nonneg _) hR.le
        _ = _ := by ring
    · simpa only [size,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (P*R^c)).le
  · intro V _ _ hv
    rw [Fintype.card_fun,Fintype.card_fin,hv,one_mul]
    refine le_trans ?_ budget.2
    exact_mod_cast Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.floor_le_ceil (P*R^c))) v

#print axioms letterBudget
end Q484.OnePlaceFull

