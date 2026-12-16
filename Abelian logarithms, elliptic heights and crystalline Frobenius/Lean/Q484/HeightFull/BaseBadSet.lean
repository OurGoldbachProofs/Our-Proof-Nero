import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Smooth.Fiber

namespace Q484.Height
open NumberField

theorem exists_base_bad_set (K : Type*) [Field K] [NumberField K] :
    ∃ S : Finset ℕ, (∀ l ∈ S, Nat.Prime l) ∧
      ∀ l : ℕ, Nat.Prime l → l ∉ S → ∀ v : Ideal (𝓞 K),
        [v.IsMaximal] → [v.LiesOver (Ideal.span {(l : ℤ)})] → Algebra.IsEtaleAt ℤ v := by
  have hd : differentIdeal ℤ (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
  obtain ⟨d, hmem, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Ideal.under_ne_bot ℤ hd)
  refine ⟨d.natAbs.primeFactors, fun l hl => (Nat.mem_primeFactors.mp hl).1, ?_⟩
  intro l hl hgood v _ hv
  have hu : Algebra.IsUnramifiedAt ℤ v := by
    apply not_dvd_differentIdeal_iff.mp
    intro h
    have hm : d ∈ v.under ℤ := (Ideal.dvd_iff_le.mp h) hmem
    rw [← hv.over] at hm
    have hdiv := Ideal.mem_span_singleton.mp hm
    exact hgood (Nat.mem_primeFactors.mpr ⟨hl, by simpa using Int.natAbs_dvd_natAbs.mpr hdiv,
      Int.natAbs_ne_zero.mpr hne⟩)
  have : Algebra.FinitePresentation ℤ (𝓞 K) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat v

end Q484.Height
