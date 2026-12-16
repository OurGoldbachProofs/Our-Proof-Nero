import Q484.SignedFull.Pair

namespace Q484.Signed
open Module
open scoped Matrix

variable {K L W ι : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup W] [Module L W] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Alar–Castella Lemma 2.3.2 with the unnormalized height matrix. -/
theorem rawRegulatorPair
    (q : ι → L) (H : Sym2 ι → L) (α β d c : K) (hd : d ≠ 0)
    (m x y : L) (ω η reg : W) (pair : W →ₗ[L] W →ₗ[L] L)
    (hω : pair ω ω = 0) (hη : pair η η = 0)
    (hωη : pair ω η = algebraMap K L d) (hηω : pair η ω = - algebraMap K L d)
    (hreg : reg = x • ω + y • (algebraMap K L α • ω + algebraMap K L β • η))
    (raw : pair reg (η + algebraMap K L c • ω) =
      ((-2 : L) • ((Matrix.of fun i j => H s(i,j)) +
        algebraMap K L c • Matrix.vecMulVec q q)).det / m^2 /
          pair ω (η + algebraMap K L c • ω) ^ (Fintype.card ι - 1)) :
    x + y * (algebraMap K L α - algebraMap K L β * algebraMap K L c) =
      (algebraMap K L (-2/d) • ((Matrix.of fun i j => H s(i,j)) +
        algebraMap K L c • Matrix.vecMulVec q q)).det / m^2 := by
  have hd' := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hd
  have hc : Fintype.card ι - 1 + 1 = Fintype.card ι := Nat.sub_add_cancel Fintype.card_pos
  simp only [hreg, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hω, hη, hωη, hηω, mul_zero, add_zero, zero_add] at raw
  apply mul_right_cancel₀ hd'
  calc
    _ = x * algebraMap K L d + y * (algebraMap K L α * algebraMap K L d) +
        algebraMap K L c * (y * (algebraMap K L β * -algebraMap K L d)) := by ring
    _ = _ := by
      rw [raw, Matrix.det_smul, Matrix.det_smul, map_div₀, map_neg, map_ofNat, div_pow]
      have hpow : algebraMap K L d ^ Fintype.card ι =
          algebraMap K L d ^ (Fintype.card ι - 1) * algebraMap K L d := by
        rw [← pow_succ, hc]
      rw [hpow]
      simp only [div_eq_mul_inv, mul_inv_rev]
      field_simp
      <;> ring

end Q484.Signed
