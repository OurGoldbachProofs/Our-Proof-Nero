import Q484.Criterion.SampleDenominator
import Q484.Readout.DyadicNorm

namespace Q484.Criterion

open NumberField Q484.Spectral FractionalIdeal
open scoped NumberField

variable {F : Type} [Field F] [NumberField F]

theorem ideal_product_away (s : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ)
    (hs : ∀ v ∈ s, v.IsMaximal) (M : Ideal (𝓞 F)) (hm : M.IsMaximal) (hM : M ∉ s) :
    ∃ u ∈ ∏ v ∈ s, v ^ e v, u ∉ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, by simp, ?_⟩
    intro h
    apply hm.ne_top
    apply top_unique
    intro x _
    simpa using M.mul_mem_left x h
  | @insert v s hv ih =>
    obtain ⟨x,hx,hxm⟩ := ih (fun w hw => hs w (Finset.mem_insert_of_mem hw))
      (fun h => hM (Finset.mem_insert_of_mem h))
    have hn : ¬ v ≤ M := by
      intro h
      have eq := (hs v (Finset.mem_insert_self _ _)).eq_of_le hm.ne_top h
      exact hM (eq ▸ Finset.mem_insert_self v s)
    obtain ⟨y,hy,hym⟩ := not_forall.mp (show ¬ ∀ y, y ∈ v → y ∈ M from hn) |>.imp
      (fun _ h => not_imp.mp h)
    rw [Finset.prod_insert hv]
    refine ⟨y ^ e v * x, Ideal.mul_mem_mul (Ideal.pow_mem_pow hy _) hx, ?_⟩
    intro h
    exact (hm.isPrime.mem_or_mem h).elim (fun h => hym (hm.isPrime.mem_of_pow_mem _ h)) hxm

theorem inverse_integral (H : Ideal (𝓞 F)) (hH : H ≠ 0)
    (η : F) (hη : η ∈ (H : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)⁻¹)
    (u : 𝓞 F) (hu : u ∈ H) :
    ∃ z : 𝓞 F, algebraMap (𝓞 F) F u * η = algebraMap (𝓞 F) F z := by
  have hu' : algebraMap (𝓞 F) F u ∈ (H : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :=
    (mem_coeIdeal _).mpr ⟨u, hu, rfl⟩
  have h := FractionalIdeal.mul_mem_mul hu' hη
  rw [mul_inv_cancel₀ (coeIdeal_ne_zero.mpr hH)] at h
  have hOne : ((1 : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 1 := by simp
  rw [← hOne] at h
  obtain ⟨z,_,hz⟩ := (mem_coeIdeal _).mp h
  exact ⟨z, hz.symm⟩

theorem original_outside (q : ℕ) (s : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ)
    (hs : ∀ v ∈ s, v.IsMaximal) (hH : (∏ v ∈ s, v ^ e v) ≠ 0)
    (R : Ideal (𝓞 F) → Subring F)
    (loc : ∀ m : Ideal (𝓞 F), m.IsMaximal → ∀ z u : 𝓞 F,
      u ∉ m → algebraMap (𝓞 F) F z / algebraMap (𝓞 F) F u ∈ R m)
    (η : F) (hη : η ∈ ((∏ v ∈ s, v ^ e v : Ideal (𝓞 F)) :
      FractionalIdeal (nonZeroDivisors (𝓞 F)) F)⁻¹)
    (M : Ideal (𝓞 F)) (hm : M.IsMaximal) (hM : M ∉ s) :
    localMultiple (2 ^ q) (R M : Set F) (2 ^ q * η) := by
  obtain ⟨u,hu,hum⟩ := ideal_product_away s e hs M hm hM
  obtain ⟨z,hz⟩ := inverse_integral _ hH η hη u hu
  have hn : algebraMap (𝓞 F) F u ≠ 0 := by
    intro h
    apply hum
    rw [show u = 0 from IsFractionRing.injective (𝓞 F) F
      (h.trans (map_zero _).symm)]
    exact M.zero_mem
  refine ⟨η, ?_, rfl⟩
  have h := loc M hm z u hum
  rw [← hz, mul_div_cancel_left₀ _ hn] at h
  exact h

end Q484.Criterion


