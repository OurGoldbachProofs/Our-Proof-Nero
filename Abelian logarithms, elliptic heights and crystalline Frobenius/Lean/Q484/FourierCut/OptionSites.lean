import Q484.FourierCut.TubeRows
import Q484.FourierCut.SiteGeometry

namespace Q484.FourierCut
open Q484.Arch

theorem finite_index_siteTube_count {d : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → (Fin d → ℝ) → ℝ)
    (h : ∀ j, ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N W : ℕ) (η : ℝ), 0 < N → 1 ≤ (W : ℝ) →
      C ≤ W → 8 * η ≤ ((W : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * η →
      (siteTube N η {x | f j x < η}).card * W ^ 40 ≤ Fintype.card (Fin d → Fin N)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N W : ℕ) (η : ℝ), 0 < N → 1 ≤ (W : ℝ) →
      C ≤ W → 8 * η ≤ ((W : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * η →
      ∀ j, (siteTube N η {x | f j x < η}).card * W ^ 40 ≤ Fintype.card (Fin d → Fin N) := by
  let e := Fintype.equivFin ι
  obtain ⟨c,C,hc,hC,hh⟩ := finite_siteTube_count (fun i => f (e.symm i)) (fun i => h (e.symm i))
  refine ⟨c,C,hc,hC,?_⟩
  intro N W η hn hw hcw he hm j
  simpa only [Equiv.symm_apply_apply] using hh N W η hn hw hcw he hm (e j)

theorem option_site_geometry {d n p : ℕ}
    (f : Option (Fin n) → Fin p → (Fin d → ℝ) → ℝ) (hd : 0 < d)
    (h : ∀ a j, ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N W : ℕ) (η : ℝ), 0 < N → 1 ≤ (W : ℝ) →
      C ≤ W → 8 * η ≤ ((W : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * η →
      (siteTube N η {x | f a j x < η}).card * W ^ 40 ≤ Fintype.card (Fin d → Fin N)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N W : ℕ) (η : ℝ), 0 < N → 1 ≤ (W : ℝ) →
      C ≤ W → 8 * η ≤ ((W : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * η →
      ∀ (D R : ℕ) (δ : ℝ), 0 < δ → (δ + 3 * η) * N ≤ D → D * W ^ 40 ≤ N →
      (2 * d + (n + 1) * p) * R ^ 40 ≤ W ^ 40 →
      ∃ (bad : Finset (Fin d → Fin N)) (S : Set (Fin d → ℝ)),
        bad.card * R ^ 40 ≤ Fintype.card (Fin d → Fin N) ∧
        (∀ x ∉ bad, 3 * η ≤ Metric.infDist (gridPoint x) Sᶜ) ∧
        (∀ y ∈ S, ∀ i, δ ≤ y i ∧ y i ≤ 1 - δ) ∧
        ∀ y ∈ S, ∀ a j, η ≤ f a j y := by
  let e := Fintype.equivFin (Option (Fin n) × Fin p)
  obtain ⟨c,C,hc,hC,hh⟩ := finite_index_siteTube_count
    (fun i : Option (Fin n) × Fin p => f i.1 i.2) (fun i => h i.1 i.2)
  refine ⟨c,C,hc,hC,?_⟩
  intro N W η hn hw hcw he hm D R δ hδ hwidth hD hscale
  let pole := fun i => {x | f (e.symm i).1 (e.symm i).2 x < η}
  obtain ⟨hcard, hdist, hedge⟩ := site_geometry pole hd hn hδ hwidth hD
    (R := R) (by simpa using hscale) (fun i => hh N W η hn hw hcw he hm (e.symm i))
  refine ⟨siteBad N D η pole, siteDomain δ pole, hcard, hdist, hedge, ?_⟩
  intro y hy a j
  have ht := hy.2 (e (a,j))
  simpa [pole] using ht

end Q484.FourierCut
