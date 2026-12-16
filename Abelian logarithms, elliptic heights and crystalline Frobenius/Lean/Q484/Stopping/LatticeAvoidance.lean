import Q484.Stopping.Normalized
import Q484.Stopping.LatticeFrequency
import Q484.Stopping.LatticeIdentity
import Q484.Stopping.LatticeEval
import Q484.Stopping.Labels

namespace Q484.Stopping

theorem lattice_avoidance {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ) (h : κ → ℂ) (he : h e ≠ 0)
    (pool : Finset ℕ) (s : Finset ℤ) (L : ℕ) (hL : (L : ℤ) = ∏ l ∈ s, l)
    (hpos : ∀ l ∈ s, 0 < l)
    (hp : Set.Pairwise (↑s : Set ℤ) (fun a b => IsCoprime a b))
    (hq : ∀ q ∈ pool, Nat.Prime q)
    (hcop : ∀ q ∈ pool, ∀ l ∈ s, IsCoprime l (q : ℤ))
    (δ ε : ℝ) (H : ℤ) (hLH : (L : ℤ) ≤ H) (hδ : δ * ‖h e‖ ≤ ε)
    (hscale : ∀ q ∈ pool, ∀ r ∈ pool, q ≠ r → 2 * δ * q * r ≤ 1)
    (hcard : (2 * L) ^ Fintype.card κ < pool.card)
    (W : Submodule ℤ (κ → ℤ))
    (hs : ∀ f : κ → ℤ, (∀ i, |f i| ≤ H) → ‖integralForm ℂ f h‖ < ε →
      ∀ v ∈ W, ∑ i, f i * v i = 0) :
    ∃ q ∈ pool, ∀ C : ℤ → Submodule ℤ (κ → ℤ),
      (∀ l ∈ s, ∀ v, l • v ∈ C l) → (∀ l ∈ s, W ⊔ C l = ⊤) →
      ∀ N : ℤ, 0 < N → ∀ d : κ → ℤ, d ≠ 0 → (∀ i, |d i| < N) →
      (∀ v : κ → ℤ, (q : ℤ) ∣ v e → (∀ l ∈ s, v ∈ C l) → N ∣ ∑ i, d i * v i) →
      ‖(N : ℂ) * h e / L‖ * δ ≤ ‖integralForm ℂ d h‖ := by
  let labels := (frequencyLabels κ L).filter fun f => f e = 0
  have hc : labels.card < pool.card :=
    lt_of_le_of_lt ((Finset.card_filter_le _ _).trans (frequencyLabels_card κ L)) hcard
  have hg : ∀ a ∈ labels, integerForm a (Pi.single e 1) = 0 ∧
      ∀ i, |integerForm a (Pi.single i 1)| < (L : ℤ) := by
    intro a ha
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp ha
    simp only [integerForm_single]
    exact ⟨h2,(mem_frequencyLabels κ L a).mp h1⟩
  obtain ⟨q,hqp,havoid⟩ := prime_separation (fun i => Pi.single i (1 : ℤ)) e
    (LinearMap.proj e) (by intro i; simp [Pi.single_apply, eq_comm])
    pool labels integerForm s L hL hpos hp hg hq hcop δ hscale hc W
    (normalizedEval e h) (normalizedEval_proj e h he)
    (normalized_stop e h L H δ ε he hLH hδ W hs)
  refine ⟨q,hqp,?_⟩
  intro C hC hsum N hN d hd hb ht
  have hqz : (0 : ℤ) < q := by exact_mod_cast (hq q hqp).pos
  have hl : (0 : ℤ) < ∏ l ∈ s, l := Finset.prod_pos hpos
  have data := lattice_frequency_coordinates s C hC d e hN hqz hl hb ht
  rw [← hL] at data hl
  obtain ⟨j,f,hj,hf,hb',hid⟩ := data
  have hm : f ∈ labels := Finset.mem_filter.mpr ⟨(mem_frequencyLabels κ L f).mpr hb',hf⟩
  have hn : ∃ i, integerForm d (Pi.single i 1) ≠ 0 := by
    simp only [integerForm_single]
    exact Function.ne_iff.mp hd
  have ha := havoid C hC hsum f hm j N hj hN.ne' (integerForm d) hn
    (by intro v; simp only [integerForm_apply, LinearMap.proj_apply]; exact lattice_identity d f e hid v)
    (by intro v hv hu; rw [integerForm_apply]; exact ht v hv hu)
  rw [normalizedEval_form] at ha
  rw [lattice_eval d f e h hqz.ne' hl.ne' he hid, norm_mul]
  push_cast
  push_cast at ha
  exact mul_le_mul_of_nonneg_left ha (norm_nonneg _)

end Q484.Stopping
