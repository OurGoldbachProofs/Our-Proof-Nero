import Q484.General.DenseSelection
import Q484.Scales.Paper
import Q484.Scales.PrimeSet
import Q484.Scales.Product

namespace Q484.NodeVary
open Filter Asymptotics Q484.Main Q484.Scales Q484.Stopping
open scoped Classical

/-- §4.2. The same dense pool and auxiliary prime supply the comparison
scale, the integral basis bound and the index lower bound. -/
theorem stoppingScales {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {x : κ → ℂ} {G : Set (κ → ℤ)} {k p b d : ℕ}
    {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} {δ : ℝ}
    (hb : 0 < b) (hδ : 0 < δ)
    (hp : ∀ᶠ r in atTop, let y := window b r (j r)
      P r ⊆ primeWindowSet y ∧ δ * ((primeWindowSet y).card : ℝ) ≤ ((P r).card : ℝ))
    (sel : ∀ᶠ r in atTop, General.DenseSelectedAt e x G k p b d r (j r) (q r) (P r)) :
    let F := fun r => General.stageSystem x G d (level b d) (cutoff b) r (j r)
    let m := fun r => sampledIndex (F r) (P r) (q r)
    let D := fun r => degree b r (j r)
    PaperScale m D ∧
      ((fun r => Real.log ((2:ℝ)^Scales.count b r (j r))) =o[atTop]
        (fun r => Real.log (D r : ℝ))) ∧
      ∀ᶠ r in atTop, D r ≤ (∏ l ∈ P r, l) ∧
        stageSize d (level b d r) (j r) ≤ m r ∧
        m r ≤ 2 * stageSize d (level b d r) (j r) ∧ ¬ p ∣ m r := by
  intro F m D
  have hj := sel.mono fun _ h => h.stage
  refine ⟨conditioned_scales (F := F) (P := P) (q := q) (k := k) (p := p)
    (e := e) (x := x) hb hj (sel.mono fun _ h => h.sampling), height_littleO hb hj, ?_⟩
  have hm := eventually_prime_set hb hj hδ P (by
    filter_upwards [hp] with r hr
    exact ⟨fun l h => ⟨(primeWindow_mem (hr.1 h)).1.le,(primeWindow_mem (hr.1 h)).2.1⟩,
      fun l h => (primeWindow_mem (hr.1 h)).2.2, hr.2⟩)
  filter_upwards [hp,hm,sel,eventually_ge_atTop 1] with r hr hc hs hr1
  obtain ⟨_,_,_,hlo,hhi,_,_,_,hall⟩ := hs.sampling
  refine ⟨?_,hlo,hhi,?_⟩
  · have ht := hc.1
    exact pow_le_product (y := window b r (j r)) (t := Scales.count b r (j r))
      (by unfold window; exact Nat.pow_pos (show 0 < r by omega))
      (fun l h => ⟨(primeWindow_mem (hr.1 h)).1.le,(primeWindow_mem (hr.1 h)).2.1⟩)
      (by omega)
  · let inst : ∀ l : ↥(P r), Fact l.val.Prime := fun l =>
      ⟨(primeWindow_mem (hr.1 l.property)).2.2⟩
    choose B hB using fun l : ↥(P r) =>
      Submodule.exists_isCompl (reducedEquationLattice l.val (F r))
    exact (hall B hB).2.1

end Q484.NodeVary
