import Q484.Signed.LengthEquiv
import Q484.Signed.LengthFinite
import Q484.Signed.PoitouTate

namespace Q484.Signed

/-- At a height-one prime of the Iwasawa algebra a finite kernel and
finite cokernel make no contribution to the two localized lengths. -/
theorem localLength_pseudo (p : ℕ) [Fact p.Prime] {A B : Type*}
    [AddCommGroup A] [Module (PowerSeries ℤ_[p]) A]
    [AddCommGroup B] [Module (PowerSeries ℤ_[p]) B]
    (f : A →ₗ[PowerSeries ℤ_[p]] B) (hk : Finite (LinearMap.ker f))
    (hc : Finite (B ⧸ LinearMap.range f))
    (q : Ideal (PowerSeries ℤ_[p])) [q.IsPrime] (hq : q.height = 1) :
    Module.length (Localization q.primeCompl) (LocalizedModule q.primeCompl A) =
      Module.length (Localization q.primeCompl) (LocalizedModule q.primeCompl B) := by
  have he : Function.Exact (LinearMap.ker f).subtype f := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
  have hf : Function.Exact f (LinearMap.range f).mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ]
  obtain ⟨⟨hi,hij,hj⟩,⟨hj',hjk,hk'⟩⟩ := pt_image_sequences
    (LinearMap.ker f).subtype f (LinearMap.range f).mkQ
    Subtype.val_injective he hf (LinearMap.range f).mkQ_surjective
  have h₁ := localLength_add q.primeCompl (LinearMap.ker f).subtype f.rangeRestrict hi hij hj
  have h₂ := localLength_add q.primeCompl (LinearMap.range f).subtype
    (LinearMap.range f).mkQ hj' hjk hk'
  have hker : Module.length (Localization q.primeCompl)
      (LocalizedModule q.primeCompl (LinearMap.ker f)) = 0 :=
    Module.length_eq_zero_iff.mpr (finite_localization_zero p (LinearMap.ker f) q hq)
  have hcok : Module.length (Localization q.primeCompl)
      (LocalizedModule q.primeCompl (B ⧸ LinearMap.range f)) = 0 :=
    Module.length_eq_zero_iff.mpr (finite_localization_zero p (B ⧸ LinearMap.range f) q hq)
  rw [h₁, h₂, hker, hcok, zero_add, add_zero]

end Q484.Signed
