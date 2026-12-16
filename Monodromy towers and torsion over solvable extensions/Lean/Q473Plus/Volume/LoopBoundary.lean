import Q473Plus.Cad.SheetAction
import Q473Plus.Volume.BoundaryData
open Filter Topology Module
namespace Q473Plus.Volume
inductive LoopBoundary (canonical : ℕ → ℝ) : Prop where
  | tower
    {ι G : Type} [Fintype ι] [Group G] {r : ℕ}
    {m : ℕ → ℕ} (hm : Tendsto (fun k => (m k : ℝ)) atTop atTop)
    (hmpos : ∀ k, 0 < m k)
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (growth : Tendsto d atTop atTop)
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
    (loops : ∀ v, Cad.SheetAction (T v) d (σ v))
    (leading : ι → ℝ)
    (hilbert : ∀ n v, ∃ p : Polynomial ℝ, p.natDegree ≤ r ∧
      p.coeff r = leading v * (↑(∑ c ∈ marked v n, e v n c * deg v n c : ℕ) : ℝ) ∧
      ∀ᶠ k in atTop, (finrank ℂ ((data n k).W v) : ℝ) = p.eval (m k : ℝ)) : LoopBoundary canonical

theorem LoopBoundary.toBoundary {v : ℕ → ℝ} (h : LoopBoundary v) : BoundaryData v := by
  cases h with
  | tower hm hmpos d hd growth data hb hs ht T weight hw marked sheets e deg σ dis card cyc mark loops lead hilb =>
    exact BoundaryData.tower hm hmpos d hd data hb hs ht T weight hw marked
      sheets e deg σ dis card cyc mark (fun i a _ ne => (loops i).decay growth a ne) lead hilb
end Q473Plus.Volume
