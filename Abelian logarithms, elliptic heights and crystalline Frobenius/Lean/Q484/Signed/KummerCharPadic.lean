import Q484.Signed.LocalKummerTate
import Q484.Signed.KummerDualBase

namespace Q484.Signed
noncomputable section
variable (p : ℕ) [Fact p.Prime]

private theorem approx_action (a : ℤ_[p]) (x : kummerPrimary p)
    {n m : ℕ} (hn : p ^ n • x.val = 0) (h : n ≤ m) :
    a.appr m • x.val = a.appr n • x.val := by
  obtain ⟨k, hk⟩ := a.dvd_appr_sub_appr n m h
  have he := Nat.sub_add_cancel (a.appr_mono h)
  rw [hk] at he
  rw [← he, add_smul, mul_comm, mul_smul, hn, smul_zero, zero_add]

private def evalPrimary (a : ℤ_[p]) (x : kummerPrimary p) :=
  a.appr (Classical.choose (show ∃ n : ℕ, p ^ n • x.val = 0 from x.property)) • x.val

private theorem evalPrimary_at (a : ℤ_[p]) (x : kummerPrimary p)
    (n : ℕ) (hn : p ^ n • x.val = 0) :
    evalPrimary p a x = a.appr n • x.val := by
  let h : ∃ m : ℕ, p ^ m • x.val = 0 := x.property
  rcases le_total (Classical.choose h) n with hl | hl
  · exact (approx_action p a x (Classical.choose_spec h) hl).symm
  · exact approx_action p a x hn hl

private theorem approx_mod (a : ℤ_[p]) (n : ℕ) :
    (a.appr n : ZMod (p ^ n)) = PadicInt.toZModPow n a := rfl

def padicToKummer : ℤ_[p] →+ KummerChar (kummerPrimary p) where
  toFun a :=
    { toFun := evalPrimary p a
      map_zero' := by simp [evalPrimary]
      map_add' := by
        intro x y
        obtain ⟨n, hn⟩ := x.property
        obtain ⟨m, hm⟩ := y.property
        have hx : p ^ (n + m) • x.val = 0 := by
          rw [pow_add, mul_comm, mul_smul, hn, smul_zero]
        have hy : p ^ (n + m) • y.val = 0 := by
          rw [pow_add, mul_smul, hm, smul_zero]
        rw [evalPrimary_at p a x _ hx, evalPrimary_at p a y _ hy,
          evalPrimary_at p a (x + y) (n + m) (by
            change p ^ (n + m) • (x.val + y.val) = 0
            rw [smul_add, hx, hy, add_zero])]
        exact smul_add _ _ _ }
  map_zero' := by
    ext x
    obtain ⟨n, hn⟩ := x.property
    change evalPrimary p 0 x = 0
    rw [evalPrimary_at p _ x n hn]
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp ((approx_mod p 0 n).trans (map_zero _))
    obtain ⟨k, hk⟩ := hd
    rw [hk, mul_comm, mul_smul, hn, smul_zero]
  map_add' := by
    intro a b
    ext x
    obtain ⟨n, hn⟩ := x.property
    change evalPrimary p (a+b) x = evalPrimary p a x + evalPrimary p b x
    rw [evalPrimary_at p _ x n hn, evalPrimary_at p a x n hn,
      evalPrimary_at p b x n hn, ← add_smul]
    apply nsmul_eq_nsmul_iff_modEq.mpr
    apply Nat.ModEq.of_dvd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn)
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_add, approx_mod, approx_mod, approx_mod, map_add]

theorem padicToKummer_fraction (a : ℤ_[p]) (n : ℕ) :
    padicToKummer p a (kummerFraction p n) = a.appr n • (kummerFraction p n).val := by
  apply evalPrimary_at
  have h := addOrderOf_nsmul_eq_zero (kummerFraction p n)
  rw [kummerFraction_order] at h
  exact congrArg Subtype.val h

private theorem fraction_criterion (a : ℤ_[p]) (n m : ℕ) :
    padicToKummer p a (kummerFraction p n) = m • (kummerFraction p n).val ↔
      PadicInt.toZModPow n a = (m : ZMod (p ^ n)) := by
  rw [padicToKummer_fraction, nsmul_eq_nsmul_iff_modEq, AddSubgroup.addOrderOf_coe,
    kummerFraction_order, ← approx_mod, ZMod.natCast_eq_natCast_iff]

theorem padicToKummer_bijective : Function.Bijective (padicToKummer p) := by
  constructor
  · intro a b he
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [← approx_mod p b n,
      ← fraction_criterion, he, padicToKummer_fraction]
  · intro χ
    let U (n : ℕ) := {a : ℤ_[p] | padicToKummer p a (kummerFraction p n) =
      χ (kummerFraction p n)}
    have hd : Antitone U := by
      apply antitone_nat_of_succ_le
      intro n a ha
      change padicToKummer p a (kummerFraction p (n + 1)) = _ at ha
      change padicToKummer p a (kummerFraction p n) = _
      rw [← kummerFraction_succ p n, map_nsmul, map_nsmul, ha]
    have ht (n : ℕ) : IsClosed (U n) ∧ (U n).Nonempty := by
      have hz : p ^ n • χ (kummerFraction p n) = 0 := by
        rw [← map_nsmul, ← kummerFraction_order p n, addOrderOf_nsmul_eq_zero, map_zero]
      obtain ⟨m, hm⟩ := kummerFraction_level p n _ hz
      have he : U n = {a : ℤ_[p] | a - (m : ℤ_[p]) ∈
          Ideal.span {(p : ℤ_[p]) ^ n}} := by
        ext a
        simp only [U, Set.mem_setOf_eq, hm, fraction_criterion,
          ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero]
      rw [he]
      refine ⟨?_, m, by simp⟩
      simp only [← PadicInt.norm_le_pow_iff_mem_span_pow]
      exact isClosed_le (by fun_prop) continuous_const
    obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      U (fun n => hd (Nat.le_succ n)) (fun n => (ht n).2) (ht 0).1.isCompact
        (fun n => (ht n).1)
    refine ⟨a, ?_⟩
    ext x
    obtain ⟨n, m, rfl⟩ := kummerFraction_surj p x
    rw [map_nsmul, map_nsmul]
    exact congrArg (fun y : AddCircle (1 : ℚ) => m • y) (Set.mem_iInter.mp ha n)

def kummerCharPadic : KummerChar (kummerPrimary p) ≃+ ℤ_[p] :=
  (AddEquiv.ofBijective (padicToKummer p) (padicToKummer_bijective p)).symm

end
end Q484.Signed
