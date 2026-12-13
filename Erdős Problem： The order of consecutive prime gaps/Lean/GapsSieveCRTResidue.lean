import Mathlib
open Finset
namespace Gaps.Sieve
noncomputable section

def crtPi (x : ℝ) (q : ℕ) (a : ZMod q) : ℕ :=
  {p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ p ≤ x}.ncard

def crtError (N q : ℕ) : ℝ :=
  ⨆ a : (ZMod q)ˣ, |((crtPi (2*N : ℝ) q a : ℝ) - crtPi (N : ℝ) q a) -
    ((Nat.primeCounting (2*N) : ℝ) - Nat.primeCounting N) / q.totient|

theorem crt_plain (N q r : ℕ) (hq : 0 < q) :
    |(∑ n ∈ Ioc N (2*N), if n ≡ r [MOD q] then (1:ℝ) else 0) - (N:ℝ)/q| ≤ 1 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have h := Nat.Ioc_filter_modEq_card N (2*N) hq r
  let x := (((2*N : ℕ) : ℚ) - r)/q
  let y := ((N : ℚ) - r)/q
  have xy : y ≤ x := by
    unfold x y
    gcongr
    omega
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono xy))] at h
  have z : ((#{n ∈ Ioc N (2*N) | n ≡ r [MOD q]} : ℕ) : ℚ) = (⌊x⌋ : ℚ) - ⌊y⌋ := by
    exact_mod_cast h
  have eq : (N:ℚ)/q = x-y := by unfold x y; push_cast; ring
  have b : |((#{n ∈ Ioc N (2*N) | n ≡ r [MOD q]} : ℕ) : ℚ) - (N:ℚ)/q| ≤ 1 := by
    rw [z,eq,abs_le]
    constructor <;> linarith [Int.floor_le x, Int.floor_le y, Int.lt_floor_add_one x, Int.lt_floor_add_one y]
  have bc := (Rat.cast_le (K := ℝ)).mpr b
  push_cast at bc
  exact bc

theorem crt_iff {W b q r n : ℕ} (co : W.Coprime q) :
    n ≡ b [MOD W] ∧ n ≡ r [MOD q] ↔ n ≡ (Nat.chineseRemainder co b r).val [MOD W*q] := by
  refine ⟨fun h => Nat.chineseRemainder_modEq_unique co h.1 h.2,fun h => ?_⟩
  obtain ⟨hw,hq⟩ := (Nat.modEq_and_modEq_iff_modEq_mul co).mpr h
  exact ⟨hw.trans (Nat.chineseRemainder co b r).property.1,
    hq.trans (Nat.chineseRemainder co b r).property.2⟩

theorem crt_residue {N W b q r : ℕ} (hw : 0 < W) (hq : 0 < q) (co : W.Coprime q) :
    |(∑ n ∈ Ioc N (2*N), if n ≡ b [MOD W] ∧ n ≡ r [MOD q] then (1:ℝ) else 0) -
      (N:ℝ)/(W*q:ℝ)| ≤ 1 := by
  simpa only [crt_iff co, Nat.cast_mul] using
    crt_plain N (W*q) (Nat.chineseRemainder co b r).val (Nat.mul_pos hw hq)

theorem crtPi_eq (N q : ℕ) (a : ZMod q) :
    (crtPi N q a : ℝ) = ∑ n ∈ Ioc 0 N, if (n:ZMod q) = a ∧ n.Prime then (1:ℝ) else 0 := by
  have eq : {p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ (p : ℝ) ≤ N} =
      ↑((Ioc 0 N).filter fun n : ℕ => (n:ZMod q) = a ∧ n.Prime) := by
    ext n
    simp only [Set.mem_ofPred_eq, Nat.cast_le, mem_coe, mem_filter, mem_Ioc]
    exact ⟨fun h => ⟨⟨h.1.pos,h.2.2⟩,h.2.1,h.1⟩, fun h => ⟨h.2.2,h.2.1,h.1.2⟩⟩
  rw [crtPi,eq,Set.ncard_coe_finset,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem crtPi_sub (N q : ℕ) (a : ZMod q) :
    (crtPi (2*N:ℝ) q a:ℝ) - crtPi (N:ℝ) q a =
      ∑ n ∈ Ioc N (2*N), if (n:ZMod q) = a ∧ n.Prime then (1:ℝ) else 0 := by
  rw [show (2*N:ℝ) = ((2*N:ℕ):ℝ) by push_cast; rfl, crtPi_eq,crtPi_eq,
    ← sum_Ioc_consecutive _ (Nat.zero_le N) (show N ≤ 2*N by omega),add_sub_cancel_left]

#print axioms crt_residue
#print axioms crtPi_sub
end
end Gaps.Sieve
