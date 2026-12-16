import Q473Plus.Volume.AtlasCost
import Q473Plus.Volume.BoundaryHilbert
import Q473Plus.Volume.Tower

open Filter Topology Module
namespace Q473Plus.Volume.Cartier

theorem positive_volume_of_resolutions
    {ι G : Type} [Fintype ι] [Group G] {r : ℕ}
    {m : ℕ → ℕ} (hm : Tendsto (fun k => (m k : ℝ)) atTop atTop)
    (hmpos : ∀ k, 0 < m k)
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (X : ℕ → ∀ k, Resolution ι (m k))
    {base : ℝ} {canonical : ℕ → ℝ} (hb : 0 < base)
    (hs : ∀ n, Tendsto (fun k =>
      (Nat.factorial (r+1) : ℝ) / (d n * (m k : ℝ) ^ (r+1)) *
        finrank ℂ (X n k).A) atTop (𝓝 base))
    (ht : ∀ n, Tendsto (fun k =>
      (Nat.factorial (r+1) : ℝ) / (d n * (m k : ℝ) ^ (r+1)) *
        finrank ℂ (X n k).regular) atTop (𝓝 (canonical n)))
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
    (intersection : ι → ℝ)
    (D : ∀ n v, BoundaryHilbertData r (marked v n) (e v n) (deg v n)
      (intersection v) m (fun k => finrank ℂ ((X n k).B v).sections)) :
    0 < liminf (fun n => (canonical n : EReal)) atTop := by
  let data := fun n k => (X n k).data
  refine positive_volume_of_boundary_data hm hmpos d hd data hb ?_ ?_ T lengthWeight hw
    marked sheets e deg σ hdis hcard hcycle hmark hfix
    (fun v => intersection v / (r.factorial : ℝ))
    (tower_boundary_hilbert hm data marked e deg intersection D)
  · intro n
    simpa only [data, Resolution.source_rank] using hs n
  · exact ht

end Q473Plus.Volume.Cartier
