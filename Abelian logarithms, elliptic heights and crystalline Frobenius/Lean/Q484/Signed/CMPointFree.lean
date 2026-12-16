import Mathlib

namespace Q484.Signed

variable {I R E L : Type*} [CommRing R] [CharZero R] [AddCommGroup E]
  [Module R E] [AddCommGroup L] {v : I → E}

theorem cm_point_free (hv : LinearIndependent R v) (a : I) (m : ℕ) (hm : 0 < m) :
    m • v a ≠ 0 := by
  intro hz
  have inj : Function.Injective (Finsupp.linearCombination R v) := hv
  have h : Finsupp.single a (m : R) = 0 := by
    apply inj
    rw [Finsupp.linearCombination_single, Nat.cast_smul_eq_nsmul, map_zero]
    exact hz
  have he := DFunLike.congr_fun h a
  simp [hm.ne'] at he

theorem cm_point_sum_free (hv : LinearIndependent R v) (a b : I) (m : ℕ) (hm : 0 < m) :
    m • (v a + v b) ≠ 0 := by
  classical
  by_cases hab : b = a
  · subst b
    rw [← two_nsmul, ← mul_smul]
    exact cm_point_free hv a _ (Nat.mul_pos hm (by decide))
  intro hz
  have inj : Function.Injective (Finsupp.linearCombination R v) := hv
  have h : Finsupp.single a (m : R) + Finsupp.single b (m : R) = 0 := by
    apply inj
    rw [map_add,Finsupp.linearCombination_single,Finsupp.linearCombination_single,
      Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,map_zero,← smul_add]
    exact hz
  have he := DFunLike.congr_fun h a
  simp [Finsupp.single_apply,hab,hm.ne'] at he

theorem cm_point_sub_free (hv : LinearIndependent R v) (a b : I) (hab : a ≠ b)
    (m : ℕ) (hm : 0 < m) : m • (v a - v b) ≠ 0 := by
  classical
  intro hz
  have inj : Function.Injective (Finsupp.linearCombination R v) := hv
  have h : Finsupp.single a (m : R) = Finsupp.single b (m : R) := by
    apply inj
    rw [Finsupp.linearCombination_single,Finsupp.linearCombination_single,
      Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
    exact sub_eq_zero.mp (by rw [← smul_sub]; exact hz)
  have he := DFunLike.congr_fun h a
  simp [Finsupp.single_apply,hab.symm,hm.ne'] at he

theorem cm_point_multiple_free {x : E} (hx : ∀ k : ℕ, 0 < k → k • x ≠ 0)
    (m : ℕ) (hm : 0 < m) (n : ℕ) (hn : 0 < n) : n • (m • x) ≠ 0 := by
  rw [← mul_smul]
  exact hx _ (Nat.mul_pos hn hm)

theorem cm_point_isogeny_ne (f : E →+ L) [Finite f.ker] {x : E}
    (hx : ∀ k : ℕ, 0 < k → k • x ≠ 0) (m : ℕ) (hm : 0 < m) :
    f (m • x) ≠ 0 := by
  intro he
  let _ := Fintype.ofFinite f.ker
  let y : f.ker := ⟨m • x, AddMonoidHom.mem_ker.mpr he⟩
  apply hx (Fintype.card f.ker * m) (Nat.mul_pos Fintype.card_pos hm)
  rw [mul_smul]
  have hy : Fintype.card f.ker • y = 0 := card_nsmul_eq_zero
  exact congrArg Subtype.val hy

theorem cm_point_isogeny_injective (hv : LinearIndependent R v) (f : E →+ L) [Finite f.ker]
    (m : ℕ) (hm : 0 < m) : Function.Injective (fun a => f (m • v a)) := by
  intro a b he
  by_contra hab
  apply cm_point_isogeny_ne f (cm_point_sub_free hv a b hab) m hm
  rw [smul_sub,map_sub]
  exact sub_eq_zero.mpr he

theorem cm_point_isogeny_ne_neg (hv : LinearIndependent R v) (f : E →+ L) [Finite f.ker]
    (a b : I) (m : ℕ) (hm : 0 < m) : f (m • v a) ≠ -f (m • v b) := by
  intro he
  apply cm_point_isogeny_ne f (cm_point_sum_free hv a b) m hm
  rw [smul_add,map_add,he,neg_add_cancel]

end Q484.Signed
