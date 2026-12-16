import Q484.JointCrystal.CurveTate
import Q484.Signed.GaloisPoint

namespace Q484.JointCrystal
open Q484.Height Filter Topology
attribute [local instance] primeFact weierstrassAction
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  [Algebra.IsIntegral K L] {E D : WeierstrassCurve.Affine K} (d : CurveBetti E L)

theorem CurveBetti.finiteLocally (N : ℕ) (hn : N ≠ 0) (g : L ≃ₐ[K] L)
    (i j : Fin 2) :
    ∀ᶠ h in 𝓝 g, d.finiteMatrix N hn h i j = d.finiteMatrix N hn g i j := by
  let x := (d.basis N hn).symm ((1 : Mat2 (ZMod N)) 0 j,(1 : Mat2 (ZMod N)) 1 j)
  have ho := Q484.Signed.galoisPointStabilizer E L x.val
  have ht : Tendsto (fun h : L ≃ₐ[K] L => g⁻¹*h) (𝓝 g) (𝓝 1) := by
    rw [← inv_mul_cancel g]
    exact (continuous_const.mul continuous_id : Continuous
      (fun h : L ≃ₐ[K] L => g⁻¹*h)).continuousAt (x := g)
  filter_upwards [ht (ho.mem_nhds (Subgroup.one_mem _))] with h hh
  have hs : (g⁻¹*h) • x.val = x.val := hh
  have he : torsionTranslate N h x = torsionTranslate N g x := by
    apply Subtype.ext
    change h • x.val = g • x.val
    rw [mul_smul, inv_smul_eq_iff] at hs
    exact hs
  change (if i = 0 then (d.basis N hn (torsionTranslate N h x)).1 else
    (d.basis N hn (torsionTranslate N h x)).2) = _
  rw [he]
  rfl

theorem CurveBetti.tateMatrix_continuous (p : Nat.Primes) :
    Continuous (fun g => d.tateMatrix g p) := by
  apply continuous_matrix
  intro i j
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : (1 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp)
  filter_upwards [d.finiteLocally (p.val^n) (pow_ne_zero _ p.property.ne_zero) g i j] with h hh
  rw [dist_eq_norm]
  have he : PadicInt.toZModPow n (d.tateMatrix h p i j) =
      PadicInt.toZModPow n (d.tateMatrix g p i j) := by
    change (PadicInt.toZModPow n).mapMatrix (d.tateMatrix h p) i j =
      (PadicInt.toZModPow n).mapMatrix (d.tateMatrix g p) i j
    rw [d.tateSpec, d.tateSpec]
    exact hh
  have hm : d.tateMatrix h p i j - d.tateMatrix g p i j ∈
      RingHom.ker (PadicInt.toZModPow n) := by rw [RingHom.mem_ker, map_sub, he, sub_self]
  rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow,
    zpow_neg, zpow_natCast, ← inv_pow] at hm
  exact hm.trans_lt hn

theorem CurveBetti.tate_continuous : Continuous d.tate := by
  apply continuous_pi
  intro p
  let f : (L ≃ₐ[K] L) →* (Mat2 ℤ_[p.val])ˣ :=
    { toFun := fun g => d.tate g p
      map_one' := congrFun (map_one d.tate) p
      map_mul' := fun g h => congrFun (map_mul d.tate g h) p }
  exact Continuous.of_coeHom_comp (f := f) (d.tateMatrix_continuous p)

theorem CurveBetti.sameDet_continuous (e : CurveBetti D L)
    (t : (L ≃ₐ[K] L) →* (∀ p : Nat.Primes, sameDet ℤ_[p.val]))
    (ht : ∀ g p, (t g p).val = (d.tate g p,e.tate g p)) : Continuous t := by
  apply continuous_pi
  intro p
  apply continuous_induced_rng.mpr
  change Continuous (fun g => (t g p).val)
  simp only [ht]
  exact ((continuous_apply p).comp d.tate_continuous).prodMk
    ((continuous_apply p).comp e.tate_continuous)

end Q484.JointCrystal
