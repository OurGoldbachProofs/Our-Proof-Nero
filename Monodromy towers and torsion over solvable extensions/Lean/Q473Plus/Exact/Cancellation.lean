import Q473Plus.Exact.Minors

namespace Q473Plus.Exact
open Filter
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {I : Type*}

theorem padicStrict (x y : ℚ_[p]) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : (x.valuation : ℚ) < (y.valuation : ℚ)) :
    x+y ≠ 0 ∧ ((x+y).valuation : ℚ) = (x.valuation : ℚ) := by
  have lt : x.valuation < y.valuation := by exact_mod_cast h
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have comp : ‖y‖ < ‖x‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hy]
    exact zpow_lt_zpow_right₀ hp (neg_lt_neg lt)
  have eq : ‖x+y‖ = ‖x‖ :=
    (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm comp.ne').trans (max_eq_left comp.le)
  have ne : x+y ≠ 0 := norm_pos_iff.mp (eq.symm ▸ norm_pos_iff.mpr hx)
  rw [Padic.norm_eq_zpow_neg_valuation ne, Padic.norm_eq_zpow_neg_valuation hx,
    zpow_right_inj₀ (by positivity : (0:ℝ) < p) hp.ne', neg_inj] at eq
  exact ⟨ne,by rw [eq]⟩

noncomputable def combined (t : Finset I) (r : I → ℚ) (a : I → ℚ_[p]) (s : ℚ) :=
  ∑ i ∈ t.filter (fun i => r i = s), a i

theorem collectSlopes (t : Finset I) (r : I → ℚ) (a : I → ℚ_[p]) (e : I → ℤ)
    (w : ℚ → ℤ) (same : ∀ i ∈ t, e i = w (r i)) :
    (∑ i ∈ t, a i * (p : ℚ_[p]) ^ e i) =
      ∑ s ∈ (t.image r).filter (fun s => combined t r a s ≠ 0),
        combined t r a s * (p : ℚ_[p]) ^ w s := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem r hi :
    ∀ i ∈ t, r i ∈ t.image r) (fun i => a i * (p : ℚ_[p]) ^ e i)]
  symm
  calc
    _ = ∑ s ∈ t.image r, combined t r a s * (p : ℚ_[p]) ^ w s := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro s hs hn
      have hz : combined t r a s = 0 := by
        by_contra h
        exact hn (Finset.mem_filter.mpr ⟨hs,h⟩)
      rw [hz,zero_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      unfold combined
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hit,he⟩ := Finset.mem_filter.mp hi
      rw [same i hit,he]

theorem survivingSlope (t : Finset ℚ) (ht : t.Nonempty) (a : ℚ → ℚ_[p])
    (nz : ∀ s ∈ t, a s ≠ 0) (P : ℕ → Prop) (w : ℕ → ℚ → ℤ) (b : ℚ → ℚ)
    (weight : ∀ n, P n → ∀ s ∈ t, (w n s : ℚ) = s*2^n + b s) :
    ∀ᶠ n in atTop, P n →
      (∑ s ∈ t, a s * (p : ℚ_[p]) ^ w n s) ≠ 0 ∧
      ((∑ s ∈ t, a s * (p : ℚ_[p]) ^ w n s).valuation : ℚ) =
        t.min' ht * 2^n + (b (t.min' ht) + (a (t.min' ht)).valuation) := by
  let f := fun n s => a s * (p : ℚ_[p]) ^ w n s
  let c := fun s => b s + ((a s).valuation : ℚ)
  have pn : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have val (n : ℕ) (hn : P n) (s : ℚ) (hs : s ∈ t) :
      ((f n s).valuation : ℚ) = s * 2^n + c s := by
    unfold f c
    rw [Padic.valuation_mul (nz s hs) (zpow_ne_zero _ pn), Padic.valuation_zpow,
      Padic.valuation_p, mul_one, Int.cast_add, weight n hn s hs]
    ring
  let r := t.min' ht
  have hr : r ∈ t := t.min'_mem ht
  have small : ∀ᶠ n : ℕ in atTop, ∀ s ∈ t.erase r, r*2^n+c r < s*2^n+c s := by
    apply (eventually_all_finset _).mpr
    intro s hs
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hs
    exact compareExponents (lt_of_le_of_ne (t.min'_le s mem) ne.symm) _ _
  filter_upwards [small] with n h hn
  have lead := leadingTerm (fun x : ℚ_[p] => (x.valuation : ℚ)) padicStrict
    (f n) (t.erase r) (f n r) (mul_ne_zero (nz r hr) (zpow_ne_zero _ pn)) (by
      intro s hs
      have mem := Finset.mem_of_mem_erase hs
      refine ⟨mul_ne_zero (nz s mem) (zpow_ne_zero _ pn),?_⟩
      rw [val n hn r hr,val n hn s mem]
      exact h s hs)
  rw [Finset.add_sum_erase t (f n) hr] at lead
  exact ⟨lead.1,lead.2.trans (val n hn r hr)⟩

end Q473Plus.Exact
