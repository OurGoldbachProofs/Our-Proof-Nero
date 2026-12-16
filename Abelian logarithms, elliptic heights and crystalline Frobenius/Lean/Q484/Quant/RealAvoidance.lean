import Q484.Quant.RoundedPool
import Q484.Quant.Cutoff
import Q484.Scales.Avoidance

namespace Q484.Quant
open Q484.Main Q484.Stopping Q484.Scales Finset

theorem real_avoidance {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : κ) (h : κ → ℂ) (he : h e ≠ 0) (F : Set (κ → ℤ))
    {t y ε δ : ℝ} (ht : 0 ≤ t) (hy : 2 ≤ y) (p w : ℕ)
    (hδ : δ * ‖h e‖ ≤ ε) (hd : 0 ≤ δ)
    (hsep : 2 * δ * (2*t) * (2*t) ≤ 1)
    (hs : ∀ f : κ → ℤ, (∀ i, |f i| ≤ (⌊(2:ℝ)^(4*y)⌋₊ : ℤ)) →
      ‖integralForm ℂ f h‖ < ε → ∀ z ∈ equationSpace ℂ F, integralForm ℂ f z = 0) :
    let P := primeWindowSet ⌊y⌋₊
    let L := ∏ l ∈ P, l
    let s := primeInts P
    max p (2 * ⌊y⌋₊) * L^w ≤ ⌊t⌋₊ →
    (2*L)^Fintype.card κ < (conditioningPool ⌊t⌋₊ (L^w) ∅).card →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (∀ l ∈ P, l < q) ∧
      ⌈t⌉₊ ≤ q * L^w ∧ q * L^w ≤ 2*⌈t⌉₊ ∧
      t ≤ ((q * L^w : ℕ) : ℝ) ∧ ((q * L^w : ℕ) : ℝ) ≤ 2*t ∧
      ∀ C : ℤ → Submodule ℤ (κ → ℤ),
        (∀ l ∈ s, ∀ v, l • v ∈ C l) → (∀ l ∈ s, integralSolutions F ⊔ C l = ⊤) →
        ∀ N : ℤ, 0 < N → ∀ a : κ → ℤ, a ≠ 0 → (∀ i, |a i| < N) →
        (∀ v : κ → ℤ, (q : ℤ) ∣ v e → (∀ l ∈ s, v ∈ C l) → N ∣ ∑ i, a i * v i) →
        ‖(N : ℂ) * h e / L‖ * δ ≤ ‖integralForm ℂ a h‖ := by
  intro P L s hb hc
  have hp : ∀ l ∈ P, Nat.Prime l := fun _ hl => (primeWindow_mem hl).2.2
  have hL : 0 < L := prod_pos fun l hl => (hp l hl).pos
  obtain ⟨hprod,hpos,hpair,hcop⟩ := primeInts_spec hp
  have hcut : L ≤ ⌊(2:ℝ)^(4*y)⌋₊ := by
    have hbig : 2*L+1 ≤ ⌊(2:ℝ)^(4*y)⌋₊ := Nat.le_floor (real_window_cutoff hy).le
    omega
  let pool := conditioningPool ⌊t⌋₊ (L^w) ∅
  have hq (q : ℕ) (hq : q ∈ pool) := rounded_pool ht (pow_pos hL w) hb hq
  have haux (q : ℕ) (hq' : q ∈ pool) (l : ℕ) (hl : l ∈ P) : l < q :=
    (hq q hq').2.2.2.1 l (primeWindow_mem hl).2.1
  have hbound (q : ℕ) (hq' : q ∈ pool) : (q:ℝ) ≤ 2*t :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_right q (pow_pos hL w))).trans
      (hq q hq').2.2.2.2.2.2.2
  have hscale : ∀ q ∈ pool, ∀ r ∈ pool, q ≠ r → 2 * δ * q * r ≤ 1 := by
    intro q ha r hb' _
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hbound q ha) (by positivity))
      (hbound r hb') (by positivity) (by positivity)).trans hsep
  obtain ⟨q,hmem,ha⟩ := lattice_avoidance e h he pool s L hprod hpos hpair
    (fun q h => (hq q h).1) (fun q h => hcop q (hq q h).1 (haux q h)) δ ε
    (⌊(2:ℝ)^(4*y)⌋₊ : ℤ) (by exact_mod_cast hcut) hδ hscale hc
    (integralSolutions F) (fun f hf he' => small_form_integral F f (hs f hf he'))
  obtain ⟨hq',_,hpq,_,hl,hu,htl,htu⟩ := hq q hmem
  exact ⟨q,hq',hpq,haux q hmem,hl,hu,htl,htu,ha⟩

end Q484.Quant
