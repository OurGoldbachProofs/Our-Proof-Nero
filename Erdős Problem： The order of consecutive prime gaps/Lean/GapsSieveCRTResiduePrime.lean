import GapsSieveCRTResidue
open Finset
namespace Gaps.Sieve
noncomputable section

theorem crt_move (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (N h : ℕ) :
    |(∑ n ∈ Ioc N (2*N), f (n+h)) - ∑ n ∈ Ioc N (2*N), f n| ≤ 2*h := by
  have eq : (∑ n ∈ Ioc N (2*N), f (n+h)) = ∑ n ∈ Ioc (N+h) (2*N+h), f n := by
    apply sum_nbij (fun n => n+h)
    · simp
    · intro x hx y hy e
      exact Nat.add_right_cancel e
    · intro x hx
      simp only [mem_coe, mem_Ioc] at hx
      exact ⟨x-h,mem_Ioc.mpr (by omega),by dsimp; omega⟩
    · intros; rfl
  have small (a : ℕ) : 0 ≤ ∑ n ∈ Ioc a (a+h), f n ∧
      ∑ n ∈ Ioc a (a+h), f n ≤ (h:ℝ) := by
    refine ⟨sum_nonneg fun n _ => (hf n).1, ?_⟩
    simpa using (sum_le_sum (s := Ioc a (a+h)) fun n _ => (hf n).2)
  rw [eq,abs_le]
  have a := sum_Ioc_consecutive f (show N ≤ N+h by omega) (show N+h ≤ 2*N+h by omega)
  have b := sum_Ioc_consecutive f (show N ≤ 2*N by omega) (show 2*N ≤ 2*N+h by omega)
  constructor <;> linarith [(small N).1,(small N).2,(small (2*N)).1,(small (2*N)).2]

theorem crt_residue_prime {N W b h q r : ℕ}
    (hw : 0 < W) (hq : 0 < q) (co : W.Coprime q)
    (hb : (b+h).Coprime W) (hr : (r+h).Coprime q) :
    |(∑ n ∈ Ioc N (2*N), if n ≡ b [MOD W] ∧ n ≡ r [MOD q] ∧ (n+h).Prime then (1:ℝ) else 0) -
      ((Nat.primeCounting (2*N) : ℝ) - Nat.primeCounting N)/(W*q).totient| ≤
    crtError N (W*q) + 2*h := by
  have : NeZero (W*q) := ⟨(Nat.mul_pos hw hq).ne'⟩
  let c := Nat.chineseRemainder co b r
  have cop : (c.val+h).Coprime (W*q) := by
    apply Nat.Coprime.mul_right
    · exact ((c.property.1.add_right h).gcd_eq).trans hb
    · exact ((c.property.2.add_right h).gcd_eq).trans hr
  let a := ZMod.unitOfCoprime (c.val+h) cop
  let f (n : ℕ) : ℝ := if (n:ZMod (W*q)) = a.val ∧ n.Prime then 1 else 0
  have eq (n : ℕ) :
      (if n ≡ b [MOD W] ∧ n ≡ r [MOD q] ∧ (n+h).Prime then (1:ℝ) else 0) = f (n+h) := by
    have iff' : n+h ≡ c.val+h [MOD W*q] ↔ n ≡ c.val [MOD W*q] :=
      ⟨Nat.ModEq.add_right_cancel' _,fun e => e.add_right _⟩
    unfold f
    simp only [← and_assoc, crt_iff co, show a.val = ((c.val+h:ℕ):ZMod (W*q)) from ZMod.coe_unitOfCoprime _ _,
      ZMod.natCast_eq_natCast_iff, iff', c]
  have bound := le_ciSup (Set.finite_range (fun u : (ZMod (W*q))ˣ =>
    |((crtPi (2*N : ℝ) (W*q) u : ℝ) - crtPi (N : ℝ) (W*q) u) -
      ((Nat.primeCounting (2*N) : ℝ) - Nat.primeCounting N) / (W*q).totient|)).bddAbove a
  change |((crtPi (2*N : ℝ) (W*q) a : ℝ) - crtPi (N : ℝ) (W*q) a) -
      ((Nat.primeCounting (2*N) : ℝ) - Nat.primeCounting N) / (W*q).totient| ≤ crtError N (W*q) at bound
  rw [crtPi_sub] at bound
  simp_rw [eq]
  rw [add_comm (crtError N (W*q))]
  exact (abs_sub_le _ (∑ n ∈ Ioc N (2*N), f n) _).trans
    (add_le_add (crt_move f (by intro n; unfold f; split <;> norm_num) N h) bound)

#print axioms crt_residue_prime
end
end Gaps.Sieve

