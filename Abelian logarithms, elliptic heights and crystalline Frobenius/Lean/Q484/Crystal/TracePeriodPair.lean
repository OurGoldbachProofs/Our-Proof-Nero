import Mathlib

namespace Q484.Crystal
open Filter
open scoped Topology PeriodPair

variable (L : PeriodPair)

theorem trace_period_connected : IsPreconnected (L.latticeᶜ : Set ℂ) :=
  (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
    (s := (L.lattice : Set ℂ)) (countable_of_Lindelof_of_discrete (X := L.lattice))).2

theorem trace_period_dx (z : ℂ) (hz : z ∉ L.lattice) :
    HasDerivAt ℘[L] (℘'[L] z) z := by
  have h := (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  rwa [L.deriv_weierstrassP] at h

theorem trace_period_not_const : ¬ ∀ z ∉ L.lattice, ℘'[L] z = 0 := by
  intro h
  obtain ⟨c,hc⟩ := L.isClosed_lattice.isOpen_compl.exists_is_const_of_deriv_eq_zero
    (trace_period_connected L) L.differentiableOn_weierstrassP
    (fun {z} hz => (trace_period_dx L z hz).deriv.trans (h z hz))
  have he : ℘[L] =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => c := by
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with z hn hz
    exact hc z (fun hm => hz ⟨hm,hn⟩)
  have ho := (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => c) 0).meromorphicOrderAt_nonneg
  rw [← meromorphicOrderAt_congr he, L.order_weierstrassP 0 L.lattice.zero_mem] at ho
  have hn : ((-2 : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ) :=
    WithTop.coe_lt_coe.mpr (by decide)
  exact (not_le.mpr hn) ho

theorem trace_period_dy (z : ℂ) (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6*(℘[L] z)^2-L.g₂/2) z := by
  have analytic : AnalyticOnNhd ℂ
      (fun u => deriv ℘'[L] u - (6*(℘[L] u)^2-L.g₂/2)) L.latticeᶜ := by
    intro u hu
    have h := L.analyticOnNhd_weierstrassP u hu
    have h' := L.analyticOnNhd_derivWeierstrassP.deriv u hu
    fun_prop
  have prod (u : ℂ) (hu : u ∈ (L.latticeᶜ : Set ℂ)) :
      ℘'[L] u * (deriv ℘'[L] u - (6*(℘[L] u)^2-L.g₂/2)) = 0 := by
    have dx := trace_period_dx L u hu
    have dy := (L.analyticOnNhd_derivWeierstrassP u hu).differentiableAt.hasDerivAt
    have rhs := (((dx.pow 3).const_mul 4).sub (dx.const_mul L.g₂)).sub_const L.g₃
    have he := (dy.pow 2).unique (rhs.congr_of_eventuallyEq (by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hu] with v hv
      exact L.derivWeierstrassP_sq v hv))
    norm_num at he
    linear_combination he / 2
  have hd := (L.analyticOnNhd_derivWeierstrassP.eq_zero_or_eq_zero_of_mul_eq_zero
    analytic prod (trace_period_connected L)).resolve_left (trace_period_not_const L)
  rw [← sub_eq_zero.mp (hd z hz)]
  exact (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt

theorem trace_period_quasi (ζ : ℂ → ℂ) (dz : ∀ u ∉ L.lattice, HasDerivAt ζ (-℘[L] u) u) :
    ∃ η : L.lattice.toAddSubgroup →+ ℂ, ∀ u ∉ L.lattice,
      ∀ w : L.lattice.toAddSubgroup, ζ (u+w.val) = ζ u + η w := by
  have avoid (u : ℂ) (hu : u ∉ L.lattice) (w : L.lattice.toAddSubgroup) :
      u + w.val ∉ L.lattice := by
    intro h
    exact hu (by simpa using L.lattice.sub_mem h w.property)
  let b := L.ω₁/2
  have hb : b ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have shift (u : ℂ) (hu : u ∉ L.lattice) (w : L.lattice.toAddSubgroup) :
      ζ (u+w.val) - ζ u = ζ (b+w.val) - ζ b := by
    have hd (v : ℂ) (hv : v ∉ L.lattice) :
        HasDerivAt (fun a => ζ (a+w.val) - ζ a) 0 v := by
      have h := ((dz _ (avoid v hv w)).comp v
        ((hasDerivAt_id' v).add_const w.val)).sub (dz v hv)
      have hp : ℘[L] (v+w.val) = ℘[L] v := L.weierstrassP_add_coe v ⟨_,w.property⟩
      rw [hp,mul_one,sub_self] at h
      exact h
    exact L.isClosed_lattice.isOpen_compl.is_const_of_deriv_eq_zero
      (trace_period_connected L) (f := fun a => ζ (a+w.val) - ζ a)
      (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
      (fun {v} hv => (hd v hv).deriv) (x := u) (y := b) hu hb
  refine ⟨{ toFun := fun w => ζ (b+w.val) - ζ b
            map_zero' := by simp
            map_add' := ?_ }, ?_⟩
  · intro w v
    change ζ (b+(w.val+v.val)) - ζ b = ζ (b+w.val) - ζ b + (ζ (b+v.val) - ζ b)
    rw [← add_assoc, ← shift _ (avoid b hb w) v]
    ring
  · intro u hu w
    exact sub_eq_iff_eq_add'.mp (shift u hu w)

end Q484.Crystal
