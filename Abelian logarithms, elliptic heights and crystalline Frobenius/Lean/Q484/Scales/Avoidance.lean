import Q484.Scales.Pool
import Q484.Scales.Cast
import Q484.Scales.PrimeSet
import Q484.Main.StageLattice
import Q484.Stopping.LatticeAvoidance

namespace Q484.Scales
open Filter Q484.Main Q484.Stopping

theorem conditioned_prime {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : κ) (h : κ → ℂ) (he : h e ≠ 0) {b d : ℕ} (hb : 0 < b) (p : ℕ)
    {j w : ℕ → ℕ} (hj : ∀ᶠ r in atTop, j r < d) (hw : ∀ᶠ r in atTop, w r ≤ d)
    {c : ℝ} (hc : 0 < c) (P : ℕ → Finset ℕ)
    (hP : ∀ᶠ r in atTop, (∀ l ∈ P r, window b r (j r) ≤ l ∧
      l ≤ 2 * window b r (j r)) ∧ (∀ l ∈ P r, Nat.Prime l) ∧
      c * (((Finset.Ioc (window b r (j r)) (2 * window b r (j r))).filter
        Nat.Prime).card : ℝ) ≤ ((P r).card : ℝ))
    (F : ℕ → Set (κ → ℤ))
    (hs : ∀ᶠ r in atTop, ∀ f : κ → ℤ, (∀ y, |f y| ≤ cutoff b r (j r)) →
      ‖integralForm ℂ f h‖ < stageError d (level b d r) (j r) →
      ∀ z ∈ equationSpace ℂ (F r), integralForm ℂ f z = 0) :
    ∀ᶠ r in atTop,
      let L := ∏ l ∈ P r, l
      let m := stageSize d (level b d r) (j r)
      let s := primeInts (P r)
      degree b r (j r) ≤ L ∧ L < 2 ^ (window b r (j r) ^ 2) ∧
      ∃ q : ℕ, q.Prime ∧ p < q ∧ (∀ l ∈ P r, l < q) ∧
        m ≤ q * L ^ w r ∧ q * L ^ w r ≤ 2*m ∧
        ∀ C : ℤ → Submodule ℤ (κ → ℤ),
        (∀ l ∈ s, ∀ v, l • v ∈ C l) → (∀ l ∈ s, integralSolutions (F r) ⊔ C l = ⊤) →
        ∀ N : ℤ, 0 < N → ∀ a : κ → ℤ, a ≠ 0 → (∀ i, |a i| < N) →
        (∀ v : κ → ℤ, (q : ℤ) ∣ v e → (∀ l ∈ s, v ∈ C l) → N ∣ ∑ i, a i * v i) →
        ‖(N : ℂ) * h e / L‖ * radius d (level b d r) (j r) (h e) ≤ ‖integralForm ℂ a h‖ := by
  have hy : ∀ᶠ r in atTop, 4 ≤ window b r (j r) :=
    along_stages hj (P := fun r i => 4 ≤ window b r i)
      (fun i _ => (window_top hb i).eventually (eventually_ge_atTop 4))
  filter_upwards [hP, hs, hy, eventually_prime_set hb hj hc P hP,
    pool_data hb (Fintype.card κ) p hj hw (h e)] with r hp hstop h4 ht hd
  intro L m s
  have hD : degree b r (j r) ≤ L := pow_le_product (by omega) hp.1 (by have := ht.1; omega)
  have hL : 0 < L := lt_of_lt_of_le (pow_pos (show 0 < window b r (j r) by omega) _) hD
  have hu := product_lt_two_pow_sq h4 hp.1
  obtain ⟨hcard, hq, hscale⟩ := hd L hL hu.le
  obtain ⟨hprod, hpos, hpair, hcop⟩ := primeInts_spec hp.2.1
  have hLH : (L:ℤ) ≤ cutoff b r (j r) := by
    unfold cutoff
    exact_mod_cast hu.le
  obtain ⟨q, hmem, ha⟩ := lattice_avoidance e h he (conditioningPool m (L ^ w r) ∅)
    s L hprod hpos hpair (fun q hq' => (hq q hq').1)
    (fun q hq' => hcop q (hq q hq').1 (fun l hl => (hq q hq').2.2.1 l (hp.1 l hl).2))
    _ _ _ hLH (radius_spec d (level b d r) (j r) (h e)).2.2 hscale hcard
    (integralSolutions (F r)) (fun f hf he' => small_form_integral (F r) f (hstop f hf he'))
  obtain ⟨hprime, hlarge, hsep, hlo, hhi⟩ := hq q hmem
  exact ⟨hD, hu, q, hprime, hlarge, fun l hl => hsep l (hp.1 l hl).2, hlo, hhi, ha⟩

end Q484.Scales
