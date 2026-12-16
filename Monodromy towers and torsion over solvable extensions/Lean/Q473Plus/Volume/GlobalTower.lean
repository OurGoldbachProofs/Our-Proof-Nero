import Q473Plus.Volume.FixedCover
import Q473Plus.Volume.AtlasTower
import Q473Plus.Volume.AtlasCost
import Q473Plus.Volume.BoundaryHilbert
import Q473Plus.Volume.Tower

open Filter Topology Module
namespace Q473Plus.Volume.Cartier

theorem positive_volume_of_finite_models
    {ι G : Type} [Fintype ι] [Group G] {r : ℕ}
    {m : ℕ → ℕ} (hm : Tendsto (fun k => (m k : ℝ)) atTop atTop)
    (hmpos : ∀ k, 0 < m k)
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (X : ℕ → ∀ k, Resolution ι (m k))
    {K : Type} [Field K] [Algebra ℂ K]
    (sections : ℕ → Submodule ℂ K) [∀ k, FiniteDimensional ℂ (sections k)]
    {δ : ℕ} (F : FiniteModel K sections (fun k => (m k : ℝ)) r δ)
    (N : ∀ k, FixedChart (m k) (F.pull k))
    (Y : ∀ n, FiniteModel K sections (fun k => (m k : ℝ)) r (d n))
    (identify : ∀ n k, (X n k).A ≃ₗ[ℂ] (Y n).pull k)
    {growth base : ℝ} {canonical : ℕ → ℝ} (hg : 0 < growth)
    (source : Tendsto (fun k => (Nat.factorial (r+1) : ℝ) / (m k : ℝ) ^ (r+1) *
      finrank ℂ (N k).A) atTop (𝓝 growth))
    (hs : Tendsto (fun k => (Nat.factorial (r+1) : ℝ) / (m k : ℝ) ^ (r+1) *
      finrank ℂ (sections k)) atTop (𝓝 base))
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
  have hb := big_from_fixed_cover F N hm hmpos hg source hs
  refine positive_volume_of_resolutions hm hmpos d hd X hb ?_ ht T lengthWeight hw
    marked sheets e deg σ hdis hcard hcycle hmark hfix intersection D
  intro n
  have h := (Y n).volume hm (fun k => by exact_mod_cast hmpos k) hs
  have h' := normalized_finite_volume (a := fun k => (finrank ℂ ((Y n).pull k) : ℝ))
    (m := fun k => (m k : ℝ) ^ (r+1)) (factor := (Nat.factorial (r+1) : ℝ)) (hd n) h
  apply h'.congr'
  filter_upwards with k
  rw [(identify n k).finrank_eq]

end Q473Plus.Volume.Cartier
