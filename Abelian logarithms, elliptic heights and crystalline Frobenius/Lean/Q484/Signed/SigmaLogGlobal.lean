import Q484.Signed.SigmaLogAgree
import Q484.Height.BernardiHeightMap

namespace Q484.Signed
open Filter Topology PowerSeries Q484.Height

theorem sigma_log_global (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K]
    [IsUltrametricDist K] [CompleteSpace K] {E : WeierstrassCurve K} {v : PowerSeries K}
    {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M]
    [T2Space M] [TotallyDisconnectedSpace M]
    (loc : G →+ M) (P : G → E.toAffine.Point)
    (d : SigmaFormalChart E v) (u w : G →+ K)
    (chart : ∀ᶠ A in comap loc (𝓝 0),
      A ≠ 0 → d.atPoint (u A) (P A) ∧ d.atPoint (w A) (P A)) : u = w := by
  obtain ⟨U,hu,near⟩ := bernardi_neighborhood loc chart
  let : (U.comap loc).FiniteIndex := bernardi_comap_finiteIndex loc U hu
  obtain ⟨m,hm,mem⟩ := common_local_multiple (A := fun _ : Unit => G) (fun _ => U.comap loc)
  let a : G →+ G := m • AddMonoidHom.id G
  have ha (A : G) : a A = m • A := by simp [a]
  have he : u.comp a = w.comp a := by
    apply sigma_log_agree p (fun A => P (a A)) d
    intro A
    filter_upwards with n
    intro B hz
    change u (a (p^n • A)) ≠ w (a (p^n • A)) at hz
    have hn : a (p^n • A) ≠ 0 := by intro h; apply hz; rw [h,map_zero,map_zero]
    exact near _ (show loc (a (p^n • A)) ∈ U by rw [ha]; exact mem () _) hn
  ext A
  have h := DFunLike.congr_fun he A
  simp only [AddMonoidHom.comp_apply,ha,map_nsmul,nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne' : (m : K) ≠ 0) h

end Q484.Signed
