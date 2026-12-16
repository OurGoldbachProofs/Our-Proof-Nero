import Q484.JointCrystal.CurveMixedRadical

open NumberField
namespace Q484.JointCrystal

variable {F : Type} [Field F] [NumberField F] (w : Ideal (𝓞 F)) [w.IsMaximal]
    {R : Type} [CommRing R] [Algebra (𝓞 F) R] [IsLocalization w.primeCompl R]
    (ι : R →ₐ[𝓞 F] F)

theorem curve_local_unit (u : Rˣ) : localPowerUnit w (ι u) := by
  have clear (x : R) : ∃ a d : 𝓞 F, d ∉ w ∧ ι x * (d : F) = (a : F) := by
    obtain ⟨⟨a,d⟩,h⟩ := IsLocalization.surj w.primeCompl x
    change x * algebraMap (𝓞 F) R d.val = algebraMap (𝓞 F) R a at h
    have e := congrArg ι h
    rw [map_mul,ι.commutes,ι.commutes] at e
    exact ⟨a,d.val,d.property,e⟩
  obtain ⟨a,d,hd,h⟩ := clear u
  obtain ⟨b,e,he,h'⟩ := clear (↑u⁻¹)
  have prod : a*b = d*e := by
    apply RingOfIntegers.ext
    change (a:F) * (b:F) = (d:F) * (e:F)
    rw [← h, ← h',mul_mul_mul_comm,← map_mul,Units.mul_inv,map_one,one_mul]
  have ha : a ∉ w := by
    intro ha
    have hh : a*b ∈ w := w.mul_mem_right _ ha
    rw [prod] at hh
    exact (w.primeCompl.mul_mem (show d ∈ w.primeCompl from hd)
      (show e ∈ w.primeCompl from he) : d*e ∉ w) hh
  exact ⟨a,d,ha,hd,(eq_div_iff (show (d:F) ≠ 0 from fun z =>
    hd ((show d = 0 from RingOfIntegers.ext z) ▸ w.zero_mem))).mpr h⟩

theorem curve_local_frame_power {L : Type} [Field L] [Algebra F L]
    (transition : R ≃ₗ[R] R) (mark : Rˣ) (x : L) (N : ℕ)
    (law : algebraMap F L (ι (transition 1)) * x ^ N = algebraMap F L (ι mark)) :
    ∃ z : F, algebraMap F L z = x ^ N ∧ localPowerUnit w z := by
  have h : transition 1 * transition.symm 1 = 1 := by
    calc
      _ = transition.symm (transition 1 • (1 : R)) := by rw [map_smul]; rfl
      _ = 1 := by rw [smul_eq_mul,mul_one,transition.symm_apply_apply]
  let u : Rˣ := ⟨transition 1,transition.symm 1,h,(mul_comm _ _).trans h⟩
  refine ⟨ι (↑(u⁻¹ * mark) : R),?_,curve_local_unit w ι (u⁻¹ * mark)⟩
  rw [Units.val_mul,map_mul,map_mul,← law,← mul_assoc,← map_mul,← map_mul]
  change algebraMap F L (ι ((↑u⁻¹ : R) * ↑u)) * x ^ N = x ^ N
  rw [Units.inv_mul,map_one,map_one,one_mul]

end Q484.JointCrystal
