import Q484.Height.BernardiLogComparison
import Q484.Height.BernardiExpMap
import Q484.Mixed.NormalizedLog

namespace Q484.Height
open Filter Topology NormedSpace Q484.Mixed

theorem bernardi_branch_map (p : ℕ) [Fact p.Prime] (K : Type) [NontriviallyNormedField K]
    [NormedAlgebra ℚ_[p] K] [CharZero K] [CompleteSpace K]
    (f : ℚ_[p]ˣ →* Multiplicative ℚ_[p]) (g : Kˣ →* Multiplicative K)
    (hf : NormalizedLog p (RingHom.id ℚ_[p]) f)
    (hg : NormalizedLog p (RingHom.id K) g) (x : ℚ_[p]ˣ) :
    algebraMap ℚ_[p] K (f x).toAdd =
      (g (Units.map (algebraMap ℚ_[p] K).toMonoidHom x)).toAdd := by
  unfold NormalizedLog at hf hg
  let F : ℚ_[p]ˣ →* Multiplicative K :=
    { toFun := fun y => Multiplicative.ofAdd (algebraMap ℚ_[p] K (f y).toAdd)
      map_one' := by simp
      map_mul' := by
        intro a b
        rw [map_mul]
        exact congrArg Multiplicative.ofAdd (map_add (algebraMap ℚ_[p] K) (f a).toAdd (f b).toAdd) }
  let G := g.comp (Units.map (algebraMap ℚ_[p] K).toMonoidHom)
  have he : F = G := by
    apply bernardi_log_comparison p
    · intro y hy
      have h₁ := hf.self_of_nhds y 1 (by simp [hy])
      have h₂ := hg.self_of_nhds (Units.map (algebraMap ℚ_[p] K).toMonoidHom y) 1
        (by change algebraMap ℚ_[p] K (y : ℚ_[p]) = _; simp [hy])
      change Multiplicative.ofAdd (algebraMap ℚ_[p] K (f y).toAdd) = _
      rw [h₁]
      exact (show Multiplicative.ofAdd (algebraMap ℚ_[p] K (0 : ℚ_[p])) = 1 by simp).trans h₂.symm
    · have ht : Tendsto (algebraMap ℚ_[p] K) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_algebraMap ℚ_[p] K).tendsto 0

      filter_upwards [hf,ht.eventually hg,bernardi_exp_map p K] with d hd hD hE y hy
      have h₁ := hd y 0 (by simp [hy])
      have h₂ := hD (Units.map (algebraMap ℚ_[p] K).toMonoidHom y) 0
        (by change algebraMap ℚ_[p] K (y : ℚ_[p]) = _; simp [hy,hE])
      change Multiplicative.ofAdd (algebraMap ℚ_[p] K (f y).toAdd) = _
      rw [h₁]
      exact h₂.symm
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun he x)

end Q484.Height
