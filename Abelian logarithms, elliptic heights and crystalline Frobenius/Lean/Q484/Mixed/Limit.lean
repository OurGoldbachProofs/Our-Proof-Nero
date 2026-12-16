import Q484.Mixed.Axis

namespace Q484.Mixed
open Filter Topology

variable {K A : Type*} [Field K] [AddCommGroup A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [T2Space A]

/-- A homomorphism of point groups extending continuously to zero is trivial.
The nonisolatedness condition is necessary for a trivially valued field. -/
theorem torus_limit_zero [TopologicalSpace K] [IsTopologicalRing K]
    [NeBot (𝓝[≠] (0 : K))]
    (f : Additive Kˣ →+ A) (F : K → A) (L : A)
    (agree : ∀ u : Kˣ, F (u : K) = f (Additive.ofMul u))
    (lim : Tendsto F (𝓝[≠] 0) (𝓝 L)) (u : Kˣ) :
    f (Additive.ofMul u) = 0 := by
  have mulLim : Tendsto (fun x : K => (u : K) * x) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [mul_zero] using
        (tendsto_const_nhds (x := (u : K))).mul
          (show Tendsto (fun x : K => x) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_ne_zero u.ne_zero hx
  have shift : Tendsto (fun x => F ((u : K) * x)) (𝓝[≠] 0)
      (𝓝 (f (Additive.ofMul u) + L)) := by
    refine ((tendsto_const_nhds (x := f (Additive.ofMul u))).add lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    let v := Units.mk0 x (show x ≠ 0 from hx)
    change f (Additive.ofMul u) + F (v : K) = F ((u * v : Kˣ) : K)
    rw [agree, agree, ← map_add]
    rfl
  have h := tendsto_nhds_unique shift (lim.comp mulLim)
  exact add_right_cancel (h.trans (zero_add L).symm)

theorem torus_limit_zero_normed {k : Type*} [NontriviallyNormedField k]
    (f : Additive kˣ →+ A) (F : k → A)
    (agree : ∀ u : kˣ, F (u : k) = f (Additive.ofMul u))
    (lim : ContinuousAt F 0) : f = 0 := by
  apply DFunLike.ext
  intro u
  exact torus_limit_zero f F (F 0) agree lim.continuousWithinAt u.toMul

variable {ι : Type*} [DecidableEq ι]

theorem torus_product_limit_zero [Fintype ι] [TopologicalSpace K] [IsTopologicalRing K]
    [NeBot (𝓝[≠] (0 : K))] (f : Additive (ι → Kˣ) →+ A)
    (limits : ∀ i : ι, ∃ (F : K → A) (L : A),
      (∀ u : Kˣ, F (u : K) = f (torusAxisHom i (Additive.ofMul u))) ∧
      Tendsto F (𝓝[≠] 0) (𝓝 L)) : f = 0 := by
  apply DFunLike.ext
  intro x
  change f x = 0
  rw [← torus_axis_decomposition x, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨F, L, agree, lim⟩ := limits i
  exact torus_limit_zero (f.comp (torusAxisHom i)) F L agree lim (x.toMul i)

end Q484.Mixed

