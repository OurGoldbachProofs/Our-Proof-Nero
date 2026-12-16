import Q484.Tubes.Division

namespace Q484.Tubes
open Metric

private theorem repeat_root {s : Set ℂ} {a : ℂ} (ha : a ∈ s)
    {n : ℕ} {b : Fin n → ℂ} (hb : ∀ i, b i ∈ s) (m : ℕ) :
    ∃ (k : ℕ) (d : Fin k → ℂ), (∀ i, d i ∈ s) ∧
      ∀ x : ℂ, (∏ i, (x - d i)) = (x - a) ^ m * ∏ i, (x - b i) := by
  induction m with
  | zero => exact ⟨n, b, hb, fun x => by simp⟩
  | succ m ih =>
    obtain ⟨k, d, hd, he⟩ := ih
    refine ⟨k + 1, Fin.cons a d, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa using hd j
    · intro x
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, he, pow_succ', mul_assoc]

private theorem extract_roots {s t : Set ℂ} (hst : s ⊆ t) (ht : IsPreconnected t)
    {w : ℂ} (hw : w ∈ t) (u : Finset ℂ) (hu : ∀ a ∈ u, a ∈ s)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f t) (hn : f w ≠ 0)
    (hz : ∀ x ∈ s, f x = 0 → x ∈ u) :
    ∃ (n : ℕ) (a : Fin n → ℂ) (g : ℂ → ℂ), (∀ i, a i ∈ s) ∧
      AnalyticOnNhd ℂ g t ∧ (∀ x ∈ s, g x ≠ 0) ∧
      ∀ x ∈ t, f x = (∏ i, (x - a i)) * g x := by
  classical
  induction u using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨0, Fin.elim0, f, fun i => Fin.elim0 i, hf, ?_, fun x _ => by simp⟩
    exact fun x hx h => Finset.notMem_empty x (hz x hx h)
  | @insert a u _ ih =>
    have ha := hu a (Finset.mem_insert_self _ _)
    have ho := hf.analyticOrderAt_ne_top_of_isPreconnected ht hw (hst ha)
      (by rw [(hf w hw).analyticOrderAt_eq_zero.mpr hn]; exact ENat.zero_ne_top)
    obtain ⟨g, hg, hga, he⟩ := remove_root hf (hst ha) ho
    have hgw : g w ≠ 0 := fun h => hn (by rw [he w, h, mul_zero])
    have hgz : ∀ x ∈ s, g x = 0 → x ∈ u := by
      intro x hx h
      rcases Finset.mem_insert.mp (hz x hx (by rw [he x, h, mul_zero])) with hxa | hxu
      · subst x
        exact (hga h).elim
      · exact hxu
    obtain ⟨n,b,v,hb,hv,hvn,hev⟩ :=
      ih (fun x hx => hu x (Finset.mem_insert_of_mem hx)) hg hgw hgz
    obtain ⟨k,d,hd,hed⟩ := repeat_root ha hb (analyticOrderNatAt f a)
    refine ⟨k,d,v,hd,hv,hvn,?_⟩
    intro x hx
    rw [he x, hev x hx, hed x, mul_assoc]

theorem disk_roots_of_ne {f : ℂ → ℂ} {c w : ℂ} {r R : ℝ} (hle : r ≤ R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hw : w ∈ closedBall c R) (hn : f w ≠ 0) :
    ∃ (n : ℕ) (a : Fin n → ℂ) (g : ℂ → ℂ), (∀ i, a i ∈ closedBall c r) ∧
      AnalyticOnNhd ℂ g (closedBall c R) ∧ (∀ x ∈ closedBall c r, g x ≠ 0) ∧
      ∀ x ∈ closedBall c R, f x = (∏ i, (x - a i)) * g x := by
  classical
  have ht := (convex_closedBall c R).isPreconnected
  have hs : closedBall c r ⊆ closedBall c R := closedBall_subset_closedBall hle
  have hfin : {x ∈ closedBall c r | f x = 0}.Finite := by
    by_contra hi
    obtain ⟨x,hx,hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi
      (isCompact_closedBall c r) (fun _ hz => hz.1)
    exact hn (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero ht (hs hx)
      ((accPt_iff_frequently_nhdsNE.mp hacc).mono (fun _ hz => hz.2)) hw)
  exact extract_roots hs ht hw hfin.toFinset (fun _ h => (hfin.mem_toFinset.mp h).1)
    hf hn (fun _ hx h => hfin.mem_toFinset.mpr ⟨hx,h⟩)

theorem disk_roots {f : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hr : 0 < r) (hle : r ≤ R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hbound : ∀ x ∈ sphere c r, f x ≠ 0) :
    ∃ (n : ℕ) (a : Fin n → ℂ) (g : ℂ → ℂ), (∀ i, a i ∈ closedBall c r) ∧
      AnalyticOnNhd ℂ g (closedBall c R) ∧ (∀ x ∈ closedBall c r, g x ≠ 0) ∧
      ∀ x ∈ closedBall c R, f x = (∏ i, (x - a i)) * g x := by
  have hd : dist (c + (r : ℂ)) c = r := by simp [dist_eq_norm, abs_of_pos hr]
  exact disk_roots_of_ne hle hf (mem_closedBall.mpr (hd.le.trans hle))
    (hbound _ (mem_sphere.mpr hd))

end Q484.Tubes
