import Q473Plus.Surface.StandardChart

namespace Q473Plus.Surface
open NormedSpace Matrix Filter Topology
variable {p : ℕ} [Fact p.Prime]

theorem open_chart (bch : SurfaceBCH p)
    (G H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p])) [CompactSpace G] [CompactSpace H]
    (symp : standardDualGroup G) (sub : H ≤ G) (op : IsOpen {g : G | g.val ∈ H})
    (F : (SurfaceEnd p)ˣ) : ∃ k, localSimilitudeChart F (dualFrame H F) k := by
  have hr : 0 < (expSeries ℚ_[p] (SurfaceEnd p)).radius := by
    obtain ⟨_,_,hr,_⟩ := bch
    exact hr
  refine framed_chart bch H F ?_
    (Eventually.of_forall (unframed_near hr H fun g => (symp g.val).mp (sub g.property)))
  let f := fun g : G => (dualFrame G 1 g).val
  have ct : Continuous f := Units.continuous_val.comp (dualFrame_continuous G 1)
  have inj : Function.Injective f := fun _ _ eq => dualFrame_injective G 1 (Units.ext eq)
  let S := f '' {g : G | g.val ∈ H}ᶜ
  have closed : IsClosed S := (op.isClosed_compl.isCompact.image ct).isClosed
  have mem : exp (0 : SurfaceEnd p) ∈ Sᶜ := by
    rw [exp_zero]
    rintro ⟨g,hg,eq⟩
    have e : g = 1 := inj (eq.trans (show 1 = f 1 by simp [f]))
    subst g
    exact hg H.one_mem
  have ce : ContinuousAt exp (0 : SurfaceEnd p) :=
    (hasFDerivAt_exp_zero_of_radius_pos hr).continuousAt
  filter_upwards [unframed_inside hr G symp,
    full_op_small _ (ce.preimage_mem_nhds (closed.isOpen_compl.mem_nhds mem))] with k h s
  intro N hN
  obtain ⟨g,eq⟩ := h N hN
  have hg : g.val ∈ H := by
    by_contra hn
    apply s N
    refine ⟨g,hn,?_⟩
    rw [eq]
    change (1 : SurfaceEnd p) * rationalOperator p (g.val⁻¹).valᵀ *
      ((1 : (SurfaceEnd p)ˣ)⁻¹).val = _
    rw [inv_one,Units.val_one,one_mul,mul_one]
  exact ⟨⟨g.val,hg⟩,eq⟩

end Q473Plus.Surface
