import Q484.General.DenseSelection
import Q484.Main.SelectedGrid

namespace Q484.Mixed
open Q484.Main Q484.Stopping Q484.Scales Filter
open scoped Classical

theorem dense_moduli {κ : Type} [Fintype κ] [DecidableEq κ] {e : κ} {x : κ → ℂ}
    {G : Set (κ → ℤ)} {k p b d c : ℕ} (hb : 0 < b) (hc : 0 < c) {j q : ℕ → ℕ}
    (h : ∀ᶠ r in atTop, Q484.General.DenseSelectedAt e x G k p b d r (j r) (q r)
      (primeWindowSet (window b r (j r)))) :
    let F := fun r => Q484.General.stageSystem x G d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let N := fun r => (sampledIndex (F r) (P r) (q r)) ^ k
    ∀ᶠ r in atTop, 0 < N r ∧ ∀ l : ↥(P r), l.val ∣ N r ∧ c.Coprime l.val := by
  intro F P N
  have hy : Tendsto (fun r => window b r (j r)) atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    exact along_stages (h.mono fun _ hh => hh.stage) (P := fun r i => n ≤ window b r i)
      (fun i _ => (window_top hb i).eventually (eventually_ge_atTop n))
  filter_upwards [h,hy.eventually (eventually_ge_atTop c)] with r hr hlarge
  obtain ⟨_,_,_,_,_,hN,_,hd,_⟩ := hr.sampling
  refine ⟨hN,fun l => ⟨hd l,?_⟩⟩
  have hlt : c < l.val := hlarge.trans_lt (primeWindow_mem l.property).1
  exact ((primeWindow_mem l.property).2.2.coprime_iff_not_dvd.mpr
    (fun h => hlt.not_ge (Nat.le_of_dvd hc h))).symm

end Q484.Mixed
