import Q484.Tensor.Comparison
import Q484.Local.Trace
import Q484.Local.TraceError

namespace Q484.Criterion

/-- Sections 3–4, single-place selection. The selector is the application
of Fan–Wan Lemma 5.2 to the prescribed finite congruence class. Its
realization from the fractional ideal and the finite inputs is separate.
The set of good places may vary with the sample. -/
theorem selectAtRadii {ι E K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (good : ι → Prop) [DecidablePred good]
    (deg : ι → ℝ) (d base localDeg P R B C D cost : ℝ)
    (hd : 0 < d) (hb : 0 < base) (hp : 0 < P) (hr : 2 ≤ R)
    (hw : ∀ i ∈ s, 0 ≤ deg i) (ht : ∑ i ∈ s, deg i = d)
    (htower : (∑ i ∈ s.filter good, deg i) * base = localDeg * d)
    (hsmall : R ^ (-C) * base < localDeg) (hcost : cost ≤ P * R ^ (B - 1))
    (emb : ι → K → ℂ) (coset : Set K)
    (select : ∀ r : ι → ℝ, (∀ i, r i = if good i then P * R ^ (B + C + 2) else -(P * R ^ B)) → cost < ∑ i ∈ s, deg i / d * r i →
      ∃ t ∈ coset, ∀ i ∈ s, ‖emb i t‖ ≤ (2 : ℝ) ^ r i)
    (x model : ι → E)
    (hsize : ∑ i ∈ s.filter (fun j => ¬ good j), ‖x i‖ ≤
      (2 : ℝ) ^ (P * R ^ (B - 1)))
    (herr : ∑ i ∈ s.filter good, ‖x i - model i‖ ≤
      (2 : ℝ) ^ (-(P * R ^ D) + 2 * P * R ^ (B - 1))) :
    ∃ t ∈ coset, ‖(∑ i ∈ s, emb i t • x i) -
      ∑ i ∈ s.filter good, emb i t • model i‖ ≤
      (2 : ℝ) ^ (-(P * R ^ B) + P * R ^ (B - 1)) +
      (2 : ℝ) ^ (-(P * R ^ D) + P * R ^ (B + C + 2) + 2 * P * R ^ (B - 1)) := by
  have hg := Q484.Tensor.sample_weight_gt (s.filter good) deg d base localDeg
    (R ^ (-C)) hd hb htower hsmall
  have hn : ∑ i ∈ s, deg i / d = 1 := by rw [← Finset.sum_div, ht, div_self hd.ne']
  have hbudget := Q484.Local.trace_radius_budget s good (fun i => deg i / d)
    (fun i hi => div_nonneg (hw i hi) hd.le) hn hp hr hg.le hcost
  obtain ⟨t, ht', hbound⟩ := select
    (fun i => if good i then P * R ^ (B + C + 2) else -(P * R ^ B)) (fun _ => rfl) hbudget
  refine ⟨t, ht', Q484.Local.trace_embedding_error s good (fun i => emb i t)
    x model P R B C D ?_ ?_ hsize herr⟩
  · intro i hi
    obtain ⟨hmem, hbad⟩ := Finset.mem_filter.mp hi
    simpa only [if_neg hbad] using hbound i hmem
  · intro i hi
    obtain ⟨hmem, hgood⟩ := Finset.mem_filter.mp hi
    simpa only [if_pos hgood] using hbound i hmem

end Q484.Criterion

