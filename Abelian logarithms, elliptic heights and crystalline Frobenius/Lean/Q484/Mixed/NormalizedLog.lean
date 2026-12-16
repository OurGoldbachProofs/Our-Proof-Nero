import Q484.Mixed.GoodExpDisk
import Q484.Mixed.DiskLogarithm
import Q484.Mixed.InverseExp

namespace Q484.Mixed
open NormedSpace Filter Topology

variable {K F : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F]
    [CompleteSpace F] {p : ℕ} [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    [IsScalarTower ℚ ℚ_[p] F]

def NormalizedLog (p : ℕ) (embed : K →+* F) (f : Kˣ →* Multiplicative F) : Prop :=
  ∀ᶠ d : F in 𝓝 0, ∀ (x : Kˣ) (z : ℤ), embed (x : K) = (p : F) ^ z * exp d →
    f x = Multiplicative.ofAdd d

theorem NormalizedLog.kill {embed : K →+* F} {f : Kˣ →* Multiplicative F}
    (h : NormalizedLog p embed f) (u : Kˣ) (hu : (u : K) = p) : f u = 1 :=
  h.self_of_nhds u 1 (by rw [hu, map_natCast, zpow_one, exp_zero, mul_one])

include hp in
theorem normalized_log_exists_unique (hsmall : ‖(p : F)‖ < 1) (embed : K →+* F) :
    ∃! f : Kˣ →* Multiplicative F, NormalizedLog p embed f := by
  obtain ⟨U,hu,hi,ho⟩ := padic_exp_local_inverse p F
  have on_disk (V : Set F) (hv : V ∈ 𝓝 (0 : F)) :
      ∃ D : AddSubgroup F, (↑D : Set F) ∈ 𝓝 0 ∧ (↑D : Set F) ⊆ V ∧
        ∃! f : Kˣ →* Multiplicative F, ∀ (x : Kˣ) (z : ℤ) (d : D),
          embed (x : K) = (p : F) ^ z * exp (d : F) →
          f x = Multiplicative.ofAdd (d : F) := by
    obtain ⟨D,hd,hv',hr,hinj,hn,ε,hε,hs⟩ := good_exp_disk
      (padic_exp_radius_pos p F) (padic_exp_continuousAt p F) hu hi ho hv
    exact ⟨D,hd,hv',logarithm_of_disk ℚ_[p] hp.out hsmall embed D
      (analyticDiskExp D hr) hinj hn ε hε hs⟩
  obtain ⟨D,hd,_,f,hf,_⟩ := on_disk _ Filter.univ_mem
  have h : NormalizedLog p embed f := by
    filter_upwards [hd] with d hmem
    exact fun x z => hf x z ⟨d,hmem⟩
  refine ⟨f,h,?_⟩
  intro g hg
  obtain ⟨D',_,sub,uniq⟩ := on_disk _ (inter_mem hg h)
  exact uniq.unique (fun x z d => (sub d.property).1 x z) (fun x z d => (sub d.property).2 x z)

end Q484.Mixed

