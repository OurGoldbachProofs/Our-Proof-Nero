import Q484.Perimeter.DetPrice

namespace Q484.Perimeter
open Real Filter Topology Q484.Spectral Q484.Tensor

/-- Final contradiction in Appendix B at the actual two-terminal price. -/
theorem terminal_no_saving {ι : Type*} {l : Filter ι} (h E B : ι → ℕ)
    (hh : Tendsto h l atTop)
    (growth : Tendsto (fun i => log (E i : ℝ) / h i) l (𝓝 (log 2)))
    (k : ℕ) (poly : ∀ᶠ i in l, (B i : ℝ) / E i ≤ (h i : ℝ)^k)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in l, ∀ (d : ℕ), d = 2^(E i) →
      ∀ C G L : Matrix (Fin d) (Fin d) ℝ, 1 = C + G + L →
      (∀ u v, ∃ a : ℤ, (2:ℝ)^(B i) * C u v = a) →
      (∀ u v, ∃ a : ℤ, G u v = (2:ℝ)^(4*E i) * a) →
      (∀ u v, |L u v| ≤ 1/(2:ℝ)^(4*E i)) →
      ∀ (T : ImageTarget), ProbeTargetData T → ∀ a b : T.Y, T.dist a b = 2 →
      2 * (E i : ℝ) - c * E i <
        T.cost Bool (fun z => if z then b else a) (fun _ => Fin d)
          (fun x => (C (x false) (x true) : ℂ)) := by
  filter_upwards [growth_dominates h E hh growth, hh.eventually (eventually_ge_atTop 1),
    hh.eventually (detLossSmall k hc), poly] with i hE hi loss hb
  intro d hd C G L eq hC hG hL T data a b hab
  obtain ⟨hr,hrank⟩ := (determinant_rank hd (hi.trans hE) C G L eq hC hG hL).2.2.2
  rw [two_site_price T data a b hab C hr]
  exact lt_of_lt_of_le (sub_lt_sub_left (loss (E i) (B i) hE hb) _) hrank

end Q484.Perimeter

#print axioms Q484.Perimeter.terminal_no_saving
