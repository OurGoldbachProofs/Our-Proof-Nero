import Q484.Mixed.RadicalFixed
import Q484.Mixed.RadicalUnit

open NumberField

namespace Q484.Mixed

theorem inertia_root {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] (v : Ideal (𝓞 K)) [v.IsMaximal] (w : Ideal (𝓞 F))
    [w.IsMaximal] (hwv : w.LiesOver v) (σ : F ≃ₐ[K] F)
    (hin : ∀ x : 𝓞 F, σ • x - x ∈ w) (N : ℕ) (hn : 0 < N) (hN : (N : 𝓞 F) ∉ w)
    (b c : 𝓞 K) (hb : b ∉ v) (hc : c ∉ v)
    (y : F) (hy : y ^ N = algebraMap K F ((b : K) / (c : K))) :
    σ y = y := by
  have hc0 : c ≠ 0 := fun e => hc (e ▸ v.zero_mem)
  obtain ⟨z, hz, hp⟩ := radical_unit c b y N hn hy hc0
  have hzv : z ∉ w := by
    intro h
    have hh : z ^ N ∈ w := by
      rw [← Nat.sub_add_cancel hn, pow_succ]
      exact w.mul_mem_left _ h
    rw [hp] at hh
    have hv : c ^ (N - 1) * b ∈ v := by rw [hwv.1]; exact hh
    exact (v.primeCompl.mul_mem (v.primeCompl.pow_mem (show c ∈ v.primeCompl from hc) _)
      (show b ∈ v.primeCompl from hb) : c ^ (N - 1) * b ∉ v) hv
  have fix : (σ • z) ^ N = z ^ N := by
    apply RingOfIntegers.ext
    change (σ (z : F)) ^ N = (z : F) ^ N
    rw [← map_pow, hz, mul_pow, hy, ← map_pow, map_mul, σ.commutes, σ.commutes]
  have e : σ (z : F) = (z : F) :=
    congrArg (fun t : 𝓞 F => (t : F)) (inertia_fixes_radical w σ hin z N hn hN hzv fix)
  rw [hz, map_mul, σ.commutes] at e
  exact mul_left_cancel₀ ((map_ne_zero_iff _ (algebraMap K F).injective).mpr
    (show (c : K) ≠ 0 from fun h => hc0 (RingOfIntegers.ext h))) e

end Q484.Mixed

