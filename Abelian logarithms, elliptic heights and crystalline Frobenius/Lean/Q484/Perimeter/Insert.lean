import Q484.Perimeter.Projective
import Q484.Perimeter.Ray
import Q484.Perimeter.Cross
import Q484.Perimeter.UpperChain
import Q484.Perimeter.Rewire

namespace Q484.Perimeter

/-- In projective coordinates the new site is at vertical infinity.
Replace the first non-leftmost vertex p on the upper hull by the
intersection z of the next supporting line with the leftmost vertical.
Every step strictly decreases the number of non-leftmost sites. -/
theorem Chart.expand {x : ℝ × ℝ} (c : Chart x)
    (T : Finset (ℝ × ℝ)) {S : Set (ℝ × ℝ)} {a : ℝ × ℝ}
    (hs : S.Finite) (pos : ∀ y ∈ S, 0 < c.s (y-x)) (ha : a ∈ S)
    (low : ∀ y ∈ S, c.U a ≤ c.U y)
    (tie : ∀ y ∈ S, c.U y = c.U a → c.R y ≤ c.R a)
    (bound : ∀ y ∈ S, c.U a < c.U y → y ∈ T) :
    Expansion S (insert x S) := by
  classical
  induction T using Finset.strongInductionOn generalizing S a with
  | _ T ih =>
    by_cases right : ∃ y ∈ S, c.U a < c.U y
    · obtain ⟨p,hp,hap,m,ep,top,last⟩ :=
        upperChain_exists hs c.U c.R ha low tie right
      rcases last with last | ⟨q,hq,hpq,n,hn,eq,top'⟩
      · refine Expansion.fan hs ha hp ?_
        intro y hy
        apply c.chord_hit (pos a ha) (pos p hp) (pos y hy) (low y hy) (last y hy)
          (m := m) (k := c.R a - m * c.U a)
        · ring
        · linarith only [ep]
        · linarith only [top y hy]
      · have larger : c.R a < c.R p - n * (c.U p - c.U a) := by
          linarith only [ep, mul_lt_mul_of_pos_right hn (sub_pos.mpr hap)]
        obtain ⟨z,hz,uz,rz,seg⟩ := c.ray_point (pos a ha) larger
        have second : c.R p = c.R z + n * (c.U p - c.U a) := by linarith only [rz]
        have hpz : p ∈ segment ℝ z q := by
          apply c.segment_pull hz (pos q hq) (pos p hp)
          rw [uz]
          exact planar_segment hap hpq second (by linarith only [eq, second])
        have fan : Expansion S (insert z S) := by
          refine Expansion.fan hs ha hp ?_
          intro y hy
          apply c.chord_pull hz (pos y hy) (pos a ha) (pos p hp)
          rw [uz]
          exact chord_cross hap (rz.symm ▸ larger) (low y hy) (top y hy)
            (by linarith only [top' y hy, second]) ep second
        apply rewire hs ha hp hq (fun h => hpq.ne (congrArg c.U h)) seg hpz fan
        apply ih (T.erase p) (Finset.erase_ssubset (bound p hp hap))
          ((hs.diff (t := {p})).insert z) _ (Set.mem_insert z _) 
        · rintro y (rfl | hy)
          · exact le_rfl
          · rw [uz]
            exact low y hy.1
        · rintro y (rfl | hy) hu
          · exact le_rfl
          · rw [uz] at hu
            exact (tie y hy.1 hu).trans (by linarith only [rz, larger])
        · rintro y (rfl | hy) hu
          · exact (lt_irrefl _ hu).elim
          · rw [uz] at hu
            exact Finset.mem_erase.mpr ⟨fun e => hy.2 (Set.mem_singleton_iff.mpr e),
              bound y hy.1 hu⟩
        · rintro y (rfl | hy)
          · exact hz
          · exact pos y hy.1
    · refine Expansion.fan hs ha ha ?_
      intro y hy
      have e := (low y hy).eq_or_lt.resolve_right fun h => right ⟨y,hy,h⟩
      exact ⟨a, c.radial_member (pos a ha) (pos y hy) e (tie y hy e.symm),
        left_mem_segment ℝ a a⟩

theorem expand_insert {S : Set (ℝ × ℝ)} {x : ℝ × ℝ} (hs : S.Finite) (hn : S.Nonempty) :
    Expansion S (insert x S) := by
  classical
  by_cases hx : x ∈ convexHull ℝ S
  · refine Expansion.same hs hn (hs.insert x) (Set.insert_nonempty _ _) ?_
    apply Set.Subset.antisymm (convexHull_mono (Set.subset_insert _ _))
    exact convexHull_min (Set.insert_subset_iff.mpr ⟨hx, subset_convexHull ℝ S⟩)
      (convex_convexHull ℝ S)
  obtain ⟨c,hc⟩ := exists_chart hs hn hx
  obtain ⟨a,ha,low,tie⟩ := leftmost_exists hs hn c.U c.R
  exact c.expand hs.toFinset hs hc ha low tie fun y hy _ => hs.mem_toFinset.mpr hy

end Q484.Perimeter
