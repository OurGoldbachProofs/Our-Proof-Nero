import Mathlib

namespace Q484.Signed
open scoped TensorProduct
open Module

variable (G : Type*) [AddCommGroup G] [Module.Finite ℤ G]

theorem mordell_torsion_ne : Nat.card (Submodule.torsion ℤ G) ≠ 0 := by
  letI : Finite (Submodule.torsion ℤ G) :=
    Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  exact Nat.card_pos.ne'

theorem mordell_finite : FiniteDimensional ℚ (ℚ ⊗[ℤ] G) := by
  infer_instance

private theorem quotient_rank :
    finrank ℤ (G ⧸ Submodule.torsion ℤ G) = finrank ℤ G := by
  let N := Submodule.torsion ℤ G
  have hz : Module.rank ℤ N = 0 := by
    by_contra hn
    obtain ⟨f,hf⟩ := Module.one_le_rank_iff.mp (Cardinal.one_le_iff_ne_zero.mpr hn)
    obtain ⟨c,hc⟩ := (Submodule.mem_torsion_iff (R := ℤ) (f 1).val).mp (f 1).property
    have he : f ((c : ℤ) • (1 : ℤ)) = f 0 := by
      rw [map_smul, map_zero]
      exact Subtype.ext hc
    exact nonZeroDivisors.ne_zero c.property (by simpa using hf he)
  have hn : finrank ℤ N = 0 := by simp [Module.finrank,hz]
  simpa only [hn,add_zero] using N.finrank_quotient_add_finrank

theorem mordell_quotient_bijective :
    Function.Bijective ((Submodule.torsion ℤ G).mkQ.baseChange ℚ) := by
  let N := Submodule.torsion ℤ G
  let b := Module.finBasis ℤ (G ⧸ N)
  choose u hu using fun i => N.mkQ_surjective (b i)
  let s := b.constr ℤ u
  have hs : N.mkQ.comp s = LinearMap.id := by
    apply b.ext
    intro i
    simp [s, hu]
  have sec (y : G ⧸ N) : N.mkQ (s y) = y := DFunLike.congr_fun hs y
  have ret (a : ℚ) (x : G) : a ⊗ₜ[ℤ] s (N.mkQ x) = a ⊗ₜ[ℤ] x := by
    have hm : s (N.mkQ x) - x ∈ N := by
      apply (Submodule.Quotient.mk_eq_zero N).mp
      change N.mkQ (s (N.mkQ x) - x) = 0
      rw [map_sub, sec, sub_self]
    obtain ⟨c,hc⟩ := (Submodule.mem_torsion_iff (R := ℤ) _).mp hm
    change (c : ℤ) • (s (N.mkQ x) - x) = 0 at hc
    have hn : ((c : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero c.property)
    apply sub_eq_zero.mp
    rw [← TensorProduct.tmul_sub]
    apply (smul_eq_zero.mp (show ((c : ℤ) : ℚ) • (a ⊗ₜ[ℤ] (s (N.mkQ x) - x)) = 0 from
      by rw [Int.cast_smul_eq_zsmul, ← TensorProduct.tmul_smul, hc, TensorProduct.tmul_zero])).resolve_left hn
  let e : (ℚ ⊗[ℤ] G) ≃ₗ[ℚ] (ℚ ⊗[ℤ] (G ⧸ N)) :=
    { N.mkQ.baseChange ℚ with
      invFun := s.baseChange ℚ
      left_inv := by
        intro z
        change s.baseChange ℚ (N.mkQ.baseChange ℚ z) = z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a x => rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, ret]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      right_inv := by
        intro z
        change N.mkQ.baseChange ℚ (s.baseChange ℚ z) = z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a x => rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, sec]
        | add x y hx hy => rw [map_add, map_add, hx, hy] }
  exact e.bijective

theorem mordell_finrank : finrank ℚ (ℚ ⊗[ℤ] G) = finrank ℤ G := by
  let e := LinearEquiv.ofBijective _ (mordell_quotient_bijective G)
  exact e.finrank_eq.trans (Module.finrank_baseChange.trans (quotient_rank G))

theorem mordell_positive (hr : 0 < finrank ℤ G) :
    Nonempty (Fin (finrank ℚ (ℚ ⊗[ℤ] G))) ∧ (⊤ : Submodule ℚ (ℚ ⊗[ℤ] G)) ≠ ⊥ := by
  letI := mordell_finite G
  have hp := (mordell_finrank G).symm ▸ hr
  haveI : Nontrivial (ℚ ⊗[ℤ] G) := Module.finrank_pos_iff.mp hp
  exact ⟨⟨⟨0,hp⟩⟩,top_ne_bot⟩

end Q484.Signed
