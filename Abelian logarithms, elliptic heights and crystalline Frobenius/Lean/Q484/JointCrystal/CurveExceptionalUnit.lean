import Q484.JointCrystal.CurveClearedInverse
import Q484.Division.Exceptions

open NumberField
namespace Q484.JointCrystal
open Q484.Division

theorem curve_exceptional_unit {K : Type} [Field K] [NumberField K]
    (d : 𝓞 K) (hd : d ≠ 0) :
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), v.IsMaximal →
        v.LiesOver (Ideal.span {(q : ℤ)}) →
        ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
          (w : Ideal (𝓞 F)) [w.IsMaximal] [w.LiesOver v],
          IsUnit (algebraMap (𝓞 F) (Localization.AtPrime w) (algebraMap (𝓞 K) (𝓞 F) d)) := by
  obtain ⟨S,hS,h⟩ := finite_prime_exceptions d hd
  refine ⟨S,hS,?_⟩
  intro q hq hn v hv hvq F hF nF aF w hw hwv
  have hm : algebraMap (𝓞 K) (𝓞 F) d ∉ w := by
    intro hmem
    apply h q hq hn v hv hvq
    rw [hwv.1]
    exact hmem
  exact IsLocalization.map_units (Localization.AtPrime w) (⟨_,hm⟩ : w.primeCompl)

end Q484.JointCrystal
