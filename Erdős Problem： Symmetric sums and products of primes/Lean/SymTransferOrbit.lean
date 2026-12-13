import SymTransferGrowth
import SymTransferCount
import SymBase
open SymPrime Filter Finset
open scoped Classical
namespace SymTransfer

def marked (ω : Ω) (σ M : ℝ) (G : Set Ω) : Set ℤ :=
  {j | 0 < j.natAbs ∧ shift j ω ∈ G ∧
    2*M < σ*((shift j ω) ↑j.natAbs + (shift j ω) (-↑j.natAbs))}

set_option maxHeartbeats 800000 in
theorem orbit {ω : Ω} {σ a M : ℝ} {G : Set Ω} (h0 : ω 0 = 0)
    (sub : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℤ in cofinite, |σ*(ω n - a*n)| ≤ ε * |(n : ℝ)|)
    (hb : ∀ᶠ r : ℕ in atTop, ((Icc 1 (3*r)).filter (fun n : ℕ =>
      (n:ℤ) ∈ marked ω σ M G ∨ -(n:ℤ) ∈ marked ω σ M G)).card ≤ 3*r/1000)
    (hg : ∀ᶠ r : ℕ in atTop, ((Icc (-(3 * (r : ℤ))) (3 * (r : ℤ))).filter
      (fun z => shift z ω ∉ G)).card ≤ r/60)
    (hf : ∃ N : ℕ, ∀ x ∈ G, ∀ r ≥ N,
      ((Icc 1 r).filter (fun n : ℕ => 0 < n ∧ 2*M < σ*(x n + x (-↑n)))).card ≤ r/100) :
    BddBelow ((fun n : ℤ => σ*(ω n - a*n)) '' {n | shift n ω ∈ G}) := by
  obtain ⟨N,hf⟩ := hf
  obtain ⟨L,hl⟩ := eventually_atTop.1 (hb.and hg)
  apply growth (M := M) (N := max 100 (max N L)) sub
  intro y hy yr
  have hr : 100 ≤ y.natAbs := by omega
  have cc := combine_bad {n | shift n ω ∈ G} (marked ω σ M G) y.natAbs
    (by simp [marked]) (hl _ (by omega)).1 (hl _ (by omega)).2
  obtain ⟨d,dl,du,ok,left,right,l2,r2⟩ := select_d _ _
    {n : ℕ | 0 < n ∧ 2*M < σ*(shift y ω n + shift y ω (-↑n))}
    y hr cc (by
      apply le_trans _ (hf _ hy y.natAbs (by omega))
      apply card_le_card
      intro n h
      simpa only [Finset.mem_filter, Set.mem_setOf_eq] using h)
  refine ⟨_,l2.1,_,r2.1,by omega,by omega,by omega,?_⟩
  have twice (b : ℤ) (mem : shift b ω ∈ G) (un : b ∉ marked ω σ M G)
      (pos : 0 < b.natAbs) : σ*(ω (2*b) - 2*ω b) ≤ 2*M := by
    have h := le_of_not_gt (fun h => un ⟨pos,mem,h⟩)
    simp only [shift,h0,add_zero] at h
    by_cases hp : 0 ≤ b
    · rw [show (b.natAbs : ℤ) + b = 2*b by omega,
        show -(b.natAbs : ℤ) + b = 0 by omega,h0] at h
      linarith
    · rw [show (b.natAbs : ℤ) + b = 0 by omega,
        show -(b.natAbs : ℤ) + b = 2*b by omega,h0] at h
      linarith
  have h₁ := twice _ left.1 left.2 (by omega)
  have h₂ := twice _ right.1 right.2 (by omega)
  have h₃ := le_of_not_gt (fun h => ok ⟨by omega,h⟩)
  simp only [shift,h0,add_zero,show (d:ℤ)+y = y+d by omega,
    show -(d:ℤ)+y = y-d by omega] at h₃
  push_cast
  linarith

#print axioms orbit
end SymTransfer
