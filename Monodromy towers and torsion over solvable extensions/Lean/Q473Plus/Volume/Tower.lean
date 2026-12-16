import Q473Plus.Volume.Assembly
import Q473Plus.Volume.Hilbert
import Q473Plus.Volume.Polynomial

open Filter Topology Module

namespace Q473Plus.Volume

/-- The numerical part of the tower theorem in boundary dimension r.
The geometrical inputs are restrictions and extension, the two volume
limits, transverse cycles and the Hilbert polynomial on each boundary.
Only the fixed-point hypothesis is asymptotic in the tower index. -/
theorem positive_volume_of_boundary_data
    {ι G : Type} [Fintype ι] [Group G] {r : ℕ}
    {m : ℕ → ℕ} (hm : Tendsto (fun k => (m k : ℝ)) atTop atTop)
    (hmpos : ∀ k, 0 < m k)
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (data : ℕ → ∀ k, Restrictions ι (m k))
    {base : ℝ} {canonical : ℕ → ℝ} (hb : 0 < base)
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
      ∀ᶠ k in atTop, (finrank ℂ ((data n k).W v) : ℝ) = p.eval (m k : ℝ)) :
    0 < liminf (fun n => (canonical n : EReal)) atTop := by
  choose coeff poly using fun n => simultaneous_hilbert_formula (r := r)
    (fun k v => (finrank ℂ ((data n k).W v) : ℝ)) m
    (fun v => leading v * (↑(∑ c ∈ marked v n, e v n c * deg v n c : ℕ) : ℝ))
    (hilbert n)
  refine volume_from_restrictions hm data
    (fun n k => (Nat.factorial (r+1) : ℝ) / (d n * (m k : ℝ) ^ (r+1)))
    (fun _ _ => by positivity) hb hs ht
    (fun v => (Nat.factorial (r+1) : ℝ) * leading v)
    (fun n v => (↑(∑ c ∈ marked v n, e v n c * deg v n c : ℕ) : ℝ) / d n)
    (fun n v (j : Fin r) => (Nat.factorial (r+1) : ℝ) * coeff n v j / d n) ?_ ?_
  · intro v
    exact markedSheetRatio_tendsto_zero (T v) (hw v) (marked v) (sheets v)
      (e v) (deg v) (σ v) d (hdis v) (hcard v) (hcycle v) (hmark v) (hfix v)
  · intro n
    filter_upwards [poly n] with k hk
    intro v
    exact normalize_hilbert (m := (m k : ℝ)) (d := (d n : ℝ))
      (by exact_mod_cast hmpos k) (by exact_mod_cast hd n)
      (Nat.factorial (r+1) : ℝ) (leading v)
      (↑(∑ c ∈ marked v n, e v n c * deg v n c : ℕ) : ℝ) (coeff n v) (hk v)

end Q473Plus.Volume
