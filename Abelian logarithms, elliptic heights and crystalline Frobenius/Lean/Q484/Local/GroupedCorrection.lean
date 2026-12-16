import Q484.Local.GroupedApproximants
import Q484.Local.GroupedHeight
import Q484.Local.GroupRank
import Q484.Local.SumGridLocal

namespace Q484.Local
open NumberField IsDedekindDomain MvPolynomial
open scoped NumberField

set_option maxHeartbeats 1800000 in
theorem groupedCorrection {F W G I D V S : Type} [Field F] [NumberField F]
    [DecidableEq G] [Fintype G] [DecidableEq D] [Fintype D] [Fintype I] [DecidableEq I]
    (fw : fullBallApproximation F)
    (K : W → Type) [∀ w, NormedField (K w)] [∀ w, Algebra F (K w)]
    (prime : W → HeightOneSpectrum (𝓞 F))
    (compat : ∀ w (x : F), ‖algebraMap F (K w) x‖ ≤ 1 → (prime w).valuation F x ≤ 1)
    (ultra : ∀ w (x y : K w), ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (t : G → ℕ) (T B c : ℕ) (ht : ∀ g, t g ≤ T)
    (r : G → Finset (FinitePlace F))
    (bad : ∀ g, FinitePlace F → Finset (Fin (t g)))
    (bad' : ∀ g, InfinitePlace F → Finset (Fin (t g)))
    (Mf : G → FinitePlace F → ℝ) (Ma : G → InfinitePlace F → ℝ)
    (f : ∀ g, Fin (t g) → FinitePlace F → ℝ) (a : ∀ g, Fin (t g) → InfinitePlace F → ℝ)
    (H R : ℝ) (hh : 0 ≤ H)
    (hc : ∀ g l, (bad g l).card ≤ c)
    (hs : ∀ g l, l ∉ r g → bad g l = ∅)
    (htwo : ∀ g (l : FinitePlace F), l ∉ r g → l ((2 : F)^B) = 1)
    (hone : ∀ g l, l ∉ r g → Mf g l = 1)
    (hval : ∀ g (l : FinitePlace F), l ∈ r g → ∃ x : F, x ≠ 0 ∧ l x = Mf g l)
    (hm : ∀ g l, 1 ≤ Mf g l) (hm' : ∀ g l, 0 < Ma g l)
    (hf : ∀ g l, l ∈ r g → Real.log (Mf g l) ≤ ∑ i, f g i l)
    (ha : ∀ g l, Real.log (Ma g l) ≤ ∑ i, a g i l)
    (hrow : ∀ g i, coefficientCost (r g) (f g i) (a g i) ≤ H)
    (hb : ballThreshold F + T * H ≤ B * Real.log 2)
    (hd : ∀ w, ‖algebraMap F (K w) ((T.factorial : F)^c * (2 : F)^B)‖⁻¹ ≤ R)
    (hr : 0 ≤ R) (idx : I ≃ Σ g, Fin (t g) × D)
    (raw : S → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) (MvPolynomial V F))
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (X Y : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hcinf : ∀ g l, (bad' g l).card ≤ c)
    (hu : ∀ g i h, ‖rowVandermonde (rowNode (s := t g) ℂ) c i h‖ ≤ X)
    (hl : ∀ g l h j, ‖rowLagrange (rowNode ℂ) (bad' g l) c h j‖ ≤ Y)
    (block : ∀ g u (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (full : ∀ g (l : FinitePlace F) u d i k r, l ((raw u g (i,k) (i,r)).coeff d) ≤ Mf g l)
    (reg : ∀ g (l : FinitePlace F) u d i, i ∉ bad g l → ∀ k r,
      l ((raw u g (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l)
    (full' : ∀ g (l : InfinitePlace F) u d i k r,
      ‖l.embedding ((raw u g (i,k) (i,r)).coeff d)‖ ≤ Ma g l)
    (reg' : ∀ g (l : InfinitePlace F) u d i, i ∉ bad' g l → ∀ k r,
      ‖l.embedding ((raw u g (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ aa l) :
    ∃ U : Matrix I I F, (1 - U).rank ≤ (∑ _g : G, c * Fintype.card D) ∧
      (∀ w i j, ‖algebraMap F (K w) (U i j)‖ ≤ max 1 R) ∧
      (∀ (l : FinitePlace F) (u : S) i j (d : V →₀ ℕ),
        l (((sumGrid idx (raw u)).map (fun q => q.coeff d) * U) i j) ≤
          max (l ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b l * (l ((T.factorial : F) ^ c))⁻¹)) ∧
      (∀ (l : InfinitePlace F) (u : S) i j (d : V →₀ ℕ),
        ‖l.embedding (((sumGrid idx (raw u)).map (fun q => q.coeff d) * U) i j)‖ ≤
          (2 : ℝ) ^ aa l + c * (X * ((2 : ℝ) ^ aa l * Y + 1))) := by
  obtain ⟨U, hv, hv', bound⟩ := groupedApproximants fw K prime compat ultra t T B c ht
    r bad bad' Mf Ma f a H R hh hc hs htwo hone hval hm hm' hf ha hrow hb hd
  refine ⟨sumGrid idx (fun g => reindexedCorrection (Equiv.refl _) (U g)),
    group_correction_rank idx U, ?_, ?_⟩
  · exact fun w => receiving_sumGrid_bound (c := fun _ => c) (algebraMap F (K w))
      (ultra w) idx U R hr (bound w)
  · exact grouped_height idx U raw B T b aa X Y hx hy ht bad bad' Mf Ma
      (fun g l => zero_lt_one.trans_le (hm g l)) hm' hc hcinf hu hl hv hv'
      block full reg full' reg'

end Q484.Local
