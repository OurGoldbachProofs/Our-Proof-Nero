import Q484.PositiveSection.ZeroJetStep
import Q484.PositiveSection.ZeroJetConvShift

namespace Q484.PositiveSection
open Q484.Readout
attribute [local instance] Q484.Readout.jetAntidiagonal
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {d : ℕ} {F R : Type} [Field F] [CharZero F] [CommRing R] [Algebra F R]
    (D : Fin d → Derivation F R R) (ev : R →ₐ[F] F)

private theorem zeroConvOrigin (a b : (Fin d → ℕ) → F) :
    jetConvolution a b 0 = a 0 * b 0 := by
  unfold jetConvolution
  refine Finset.sum_eq_single_of_mem (0,0)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _)) ?_
  intro ij hij hne
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  exact (hne (Prod.ext (le_bot_iff.mp (le_self_add.trans_eq he))
    (le_bot_iff.mp (le_add_self.trans_eq he)))).elim

private theorem zeroConvEuler (a b : (Fin d → ℕ) → F) (k : Fin d → ℕ) :
    ((∑ i, k i : ℕ) : F) * jetConvolution a b k =
    jetConvolution (fun u => ((∑ i, u i : ℕ) : F) * a u) b k +
      jetConvolution (fun u => ((∑ i, u i : ℕ) : F) * b u) a k := by
  rw [zeroJetConvComm (fun u => ((∑ i, u i : ℕ) : F) * b u) a]
  unfold jetConvolution
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have he : (∑ i, k i) = (∑ i, ij.1 i) + ∑ i, ij.2 i := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  rw [he, Nat.cast_add]
  ring

private theorem zeroConvStep (s : R) (b : (Fin d → ℕ) → F) (k : Fin d → ℕ) :
    jetConvolution (fun u => ((∑ i, u i : ℕ) : F) * algebraicJet (fun i => D i) ev s u) b k =
      ∑ i : Fin d, if Pi.single i 1 ≤ k then
        jetConvolution (algebraicJet (fun i => D i) ev (D i s)) b (k - Pi.single i 1) else 0 := by
  simp_rw [zeroJetStep D ev, ← zeroJetConvShift]
  unfold jetConvolution
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

theorem zeroJetMul (s t : R) :
    algebraicJet (fun i => D i) ev (s*t) =
      jetConvolution (algebraicJet (fun i => D i) ev s) (algebraicJet (fun i => D i) ev t) := by
  funext k
  suffices ht : ∀ m : ℕ, ∀ k : Fin d → ℕ, (∑ i, k i) = m → ∀ s t : R,
      algebraicJet (fun i => D i) ev (s*t) k =
      jetConvolution (algebraicJet (fun i => D i) ev s) (algebraicJet (fun i => D i) ev t) k from
    ht _ k rfl s t
  intro m
  induction m with
  | zero =>
    intro k hk s t
    have he : k = 0 := by
      funext i
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := k)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hk)
    rw [he, zeroConvOrigin, zeroJetOrigin, zeroJetOrigin, zeroJetOrigin, map_mul]
  | succ m ih =>
    intro k hk s t
    have hne : ((∑ i, k i : ℕ) : F) ≠ 0 := by
      rw [hk]
      exact_mod_cast Nat.succ_ne_zero m
    apply mul_left_cancel₀ hne
    rw [zeroJetStep, zeroConvEuler, zeroConvStep, zeroConvStep, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : Pi.single i 1 ≤ k
    · have hdeg : (∑ j, (k - Pi.single i 1 : Fin d → ℕ) j) = m := by
        have h := congrArg (fun u : Fin d → ℕ => ∑ j, u j) (add_tsub_cancel_of_le hi)
        simp [Pi.single_apply, Finset.sum_add_distrib, hk] at h ⊢
        omega
      rw [if_pos hi, if_pos hi, if_pos hi, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        zeroJetAdd, Pi.add_apply, ← ih _ hdeg (D i s) t, ← ih _ hdeg (D i t) s,
        mul_comm (D i s) t, mul_comm (D i t) s, add_comm]
    · simp [hi]

end Q484.PositiveSection
#print axioms Q484.PositiveSection.zeroJetMul

