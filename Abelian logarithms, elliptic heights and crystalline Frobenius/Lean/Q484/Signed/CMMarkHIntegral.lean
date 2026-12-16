import Q484.HeightGrid.HJet

namespace Q484.Signed
open Q484.HeightGrid NumberField

variable {F : Type*} [NormedField F] [NumberField F]

theorem cm_mark_h_integral {base : ℕ} {x y b : ℕ → F} {g₂ : F}
    (jet : HJet x y b g₂)
    (hx : ∃ z : 𝓞 F, (base : F) * x 0 = algebraMap (𝓞 F) F z)
    (hy : ∃ z : 𝓞 F, (base : F)^2 * y 0 = algebraMap (𝓞 F) F z)
    (hb : ∃ z : 𝓞 F, (base : F) * b 0 = algebraMap (𝓞 F) F z)
    (hg : ∃ z : 𝓞 F, (base : F)^3 * g₂ / 2 = algebraMap (𝓞 F) F z)
    (n : ℕ) :
    (∃ z : 𝓞 F, (base : F)^(n+1) * x n = algebraMap (𝓞 F) F z) ∧
    (∃ z : 𝓞 F, (base : F)^(n+2) * y n = algebraMap (𝓞 F) F z) ∧
    (∃ z : 𝓞 F, (base : F)^(n+1) * b n = algebraMap (𝓞 F) F z) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [Nat.zero_add, pow_one] using And.intro hx (And.intro hy hb)
    | succ n =>
      obtain ⟨hxn,hyn,_⟩ := ih n (Nat.lt_succ_self n)
      refine ⟨?_,?_,?_⟩
      · rw [jet.dx]
        exact hyn
      · have hs (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
            ∃ z : 𝓞 F, (base : F)^(n+3) * ((n.choose i : F) * (x i * x (n-i))) =
              algebraMap (𝓞 F) F z := by
          have hi' := Finset.mem_range.mp hi
          obtain ⟨a,ha⟩ := (ih i hi').1
          obtain ⟨c,hc⟩ := (ih (n-i) (by omega)).1
          refine ⟨base * (n.choose i : 𝓞 F) * (a * c), ?_⟩
          simp only [map_mul, map_natCast, ← ha, ← hc]
          rw [show n+3 = 1 + (i+1) + (n-i+1) by omega, pow_add, pow_add, pow_one]
          ring
        choose! z hz using hs
        have ht : ∃ t : 𝓞 F, (base : F)^(n+3) * (if n = 0 then g₂ / 2 else 0) =
            algebraMap (𝓞 F) F t := by
          by_cases h : n = 0
          · subst n
            simpa only [ite_true, Nat.zero_add, ← mul_div_assoc] using hg
          · exact ⟨0, by rw [ite_eq_right h, mul_zero, map_zero]⟩
        obtain ⟨t,ht⟩ := ht
        refine ⟨6 * (∑ i ∈ Finset.range (n+1), z i) - t, ?_⟩
        rw [jet.dy, mul_sub, mul_left_comm _ (6 : F), Finset.mul_sum, map_sub,
          map_mul, map_sum, ← ht]
        have h6 : algebraMap (𝓞 F) F 6 = 6 := by
          simpa only [Nat.cast_ofNat] using map_natCast (algebraMap (𝓞 F) F) 6
        rw [h6, Finset.sum_congr rfl hz]
      · obtain ⟨a,ha⟩ := hxn
        refine ⟨base * a, ?_⟩
        rw [jet.db, map_mul, map_natCast, ← ha, pow_succ _ (n+1)]
        ring

end Q484.Signed



