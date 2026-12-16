import Mathlib

namespace Q484.Stopping

/-- Clearing common denominators turns a rational relation on integral
vectors into an integral relation, with no saturation hypothesis. -/
theorem rationalRank {κ : Type*} [Fintype κ]
    (L : Submodule ℤ (κ → ℤ)) (U : Submodule ℚ (κ → ℚ))
    (h : ∀ x ∈ L, (fun i => (x i : ℚ)) ∈ U) :
    Module.finrank ℤ L ≤ Module.finrank ℚ U := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℤ L
  let b : Module.Basis ι ℤ L := Module.Free.chooseBasis ℤ L
  let _ : Fintype ι := Fintype.ofFinite ι
  let a : ι → U := fun j => ⟨fun i => ((b j : κ → ℤ) i : ℚ), h _ (b j).property⟩
  have li : LinearIndependent ℚ a := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    let m : ℤ := ∏ i, ((c i).den : ℤ)
    have hm : 0 < m := Finset.prod_pos fun i _ => by exact_mod_cast (c i).den_pos
    have div (i : ι) : ((c i).den : ℤ) ∣ m :=
      Finset.dvd_prod_of_mem (fun k => ((c k).den : ℤ)) (Finset.mem_univ i)
    choose t ht using div
    let z : ι → ℤ := fun i => (c i).num * t i
    have hz (i : ι) : (m : ℚ) * c i = (z i : ℚ) := by
      simp only [z, ht i, Int.cast_mul, Int.cast_natCast]
      rw [show ((c i).den : ℚ) * t i * c i = c i * (c i).den * t i by ring,
        Rat.mul_den_eq_num]
    have he : ∑ i, z i • b i = 0 := by
      apply Subtype.ext
      funext k
      have hk := congrArg (fun x : U => x.val k) hc
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
        Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, a] at hk ⊢
      apply Int.cast_injective (α := ℚ)
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero, ← hz, mul_assoc,
        ← Finset.mul_sum, hk, mul_zero]
    have hj := Fintype.linearIndependent_iff.mp b.linearIndependent z he j
    have hn : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    exact (mul_eq_zero.mp ((hz j).trans (by rw [hj, Int.cast_zero]))).resolve_left hn
  rw [Module.finrank_eq_card_basis b]
  exact li.fintype_card_le_finrank

end Q484.Stopping
