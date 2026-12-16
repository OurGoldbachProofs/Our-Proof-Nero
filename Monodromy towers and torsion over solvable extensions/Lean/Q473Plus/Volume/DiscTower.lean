import Q473Plus.Volume.GlobalTower
import Q473Plus.Volume.Cycles

open Filter Topology Module
open scoped Classical
namespace Q473Plus.Volume.Cartier

noncomputable def discMarked {G C : Type} [Group G] [Fintype C]
    (T : G) (weight : ℝ) (e : C → ℕ) : Finset C :=
  Finset.univ.filter fun c => MarkedIndex (orderOf T) weight (e c)

def discEmbedding {C S : Type} {e deg : C → ℕ}
    (E : (Σ c, Fin (e c) × Fin (deg c)) ≃ S) (c : C) :
    (Fin (e c) × Fin (deg c)) ↪ S where
  toFun := fun z => E ⟨c, z⟩
  inj' := fun _ _ h => (Sigma.mk.inj (E.injective h)).2 |> eq_of_heq

open Fin.CommRing in
theorem positive_volume_of_disc_charts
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
    [∀ v n, Fintype (C v n)]
    (e deg : ∀ v n, C v n → ℕ) [∀ v n c, NeZero (e v n c)]
    (σ : ι → ∀ n, Equiv.Perm (S n))
    (E : ∀ v n, (Σ c, Fin (e v n c) × Fin (deg v n c)) ≃ S n)
    (step : ∀ v n c i j, σ v n (E v n ⟨c, i, j⟩) = E v n ⟨c, i+1, j⟩)
    (hfix : ∀ v (a : ℕ), 0 < a → T v ^ a ≠ 1 →
      Tendsto (fun n => ((fixedSheets (σ v n) a).card : ℝ) / d n) atTop (𝓝 0))
    (intersection : ι → ℝ)
    (D : ∀ n v, BoundaryHilbertData r (discMarked (T v) (lengthWeight v) (e v n)) (e v n) (deg v n)
      (intersection v) m (fun k => finrank ℂ ((X n k).B v).sections)) :
    0 < liminf (fun n => (canonical n : EReal)) atTop := by
  refine positive_volume_of_finite_models hm hmpos d hd X sections F N Y identify hg
    source hs ht T lengthWeight hw
    (fun v n => discMarked (T v) (lengthWeight v) (e v n))
    (fun v n c => cycleSheets (discEmbedding (E v n) c)) e deg σ ?_ ?_ ?_ ?_
    hfix intersection D
  · intro v n
    apply cycleSheets_disjoint
    intro c _ b _ hne i j he
    exact hne (congrArg Sigma.fst ((E v n).injective he))
  · intro v n c _
    exact cycleSheets_card _
  · intro v n c _
    exact cycleSheets_fixed _ _ (step v n c)
  · intro v n c h
    exact (Finset.mem_filter.mp h).2

end Q473Plus.Volume.Cartier
