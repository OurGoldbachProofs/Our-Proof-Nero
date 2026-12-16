import Q473Plus.Volume.Tower
open Filter Topology Module
namespace Q473Plus.Volume
inductive BoundaryData (canonical : ℕ → ℝ) : Prop where
  | tower
    {ι G : Type} [Fintype ι] [Group G] {r : ℕ}
    {m : ℕ → ℕ} (hm : Tendsto (fun k => (m k : ℝ)) atTop atTop)
    (hmpos : ∀ k, 0 < m k)
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (data : ℕ → ∀ k, Restrictions ι (m k))
    {base : ℝ}  (hb : 0 < base)
    (hs : ∀ n, Tendsto (fun k =>
      (Nat.factorial (r+1) : ℝ) / (d n * (m k : ℝ) ^ (r+1)) *
        finrank ℂ ((data n k).V 0)) atTop (𝓝 base))
    (ht : ∀ n, Tendsto (fun k =>
      (Nat.factorial (r+1) : ℝ) / (d n * (m k : ℝ) ^ (r+1)) *
        finrank ℂ (data n k).P) atTop (𝓝 (canonical n)))
    (T : ι → G) (lengthWeight : ι → ℝ) (hw : ∀ v, 0 < lengthWeight v)
    {C : ι → ℕ → Type} {S : ℕ → Type} [∀ n, Fintype (S n)]
    (marked : ∀ v n, Finset (C v n))
    (sheets : ∀ v n, C v n → Finset (S n))
    (e deg : ∀ v n, C v n → ℕ) (σ : ι → ∀ n, Equiv.Perm (S n))
    (hdis : ∀ v n, (marked v n : Set (C v n)).PairwiseDisjoint (sheets v n))
    (hcard : ∀ v n c, c ∈ marked v n →
      (sheets v n c).card = e v n c * deg v n c)
    (hcycle : ∀ v n c, c ∈ marked v n →
      ∀ x ∈ sheets v n c, (σ v n ^ e v n c) x = x)
    (hmark : ∀ v n c, c ∈ marked v n →
      MarkedIndex (orderOf (T v)) (lengthWeight v) (e v n c))
    (hfix : ∀ v (a : ℕ), 0 < a → T v ^ a ≠ 1 →
      Tendsto (fun n => ((fixedSheets (σ v n) a).card : ℝ) / d n) atTop (𝓝 0))
    (leading : ι → ℝ)
    (hilbert : ∀ n v, ∃ p : Polynomial ℝ, p.natDegree ≤ r ∧
      p.coeff r = leading v * (↑(∑ c ∈ marked v n, e v n c * deg v n c : ℕ) : ℝ) ∧
      ∀ᶠ k in atTop, (finrank ℂ ((data n k).W v) : ℝ) = p.eval (m k : ℝ)) : BoundaryData canonical

theorem BoundaryData.positive {v : ℕ → ℝ} (h : BoundaryData v) :
    0 < liminf (fun n => (v n : EReal)) atTop := by
  cases h with
  | tower hm hmpos d hd data hb hs ht T weight hw marked sheets e deg σ dis card cyc mark fix lead hilb =>
    exact positive_volume_of_boundary_data hm hmpos d hd data hb hs ht T weight hw marked
      sheets e deg σ dis card cyc mark fix lead hilb
end Q473Plus.Volume
