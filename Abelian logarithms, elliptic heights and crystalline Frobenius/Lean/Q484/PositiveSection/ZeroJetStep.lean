import Q484.Readout.AlgebraicJet
import Q484.Readout.JetConvolution

namespace Q484.PositiveSection
open Q484.Readout
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {d : ℕ} {F R : Type} [Field F] [CharZero F] [CommRing R] [Algebra F R]
    (D : Fin d → Derivation F R R) (ev : R →ₐ[F] F)

theorem zeroJetOrigin (s : R) :
    algebraicJet (fun i => D i) ev s 0 = ev s := by
  unfold algebraicJet
  have hz : (∑ i, (0 : Fin d → ℕ) i) = 0 := by simp
  rw [hz]
  have he (u : Fin 0 → Fin d) : wordIndex ⟨0,u⟩ = 0 := by
    funext i
    simp [wordIndex]
  simp [wordCoefficient, wordDeriv, he]

theorem zeroJetAdd (s t : R) :
    algebraicJet (fun i => D i) ev (s+t) =
      algebraicJet (fun i => D i) ev s + algebraicJet (fun i => D i) ev t := by
  have hadd (m : ℕ) (a : Fin m → Fin d) (x y : R) :
      wordDeriv (fun i => D i) a (x+y) =
        wordDeriv (fun i => D i) a x + wordDeriv (fun i => D i) a y := by
    induction m generalizing x y with
    | zero => rfl
    | succ m ih => simp only [wordDeriv, map_add, ih]
  funext k
  simp only [Pi.add_apply, algebraicJet, wordCoefficient, hadd, map_add, add_div,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by split <;> simp

theorem zeroJetConst (a : F) :
    algebraicJet (fun i => D i) ev (algebraMap F R a) =
      fun k => if k = 0 then a else 0 := by
  have hz (m : ℕ) (u : Fin m → Fin d) : wordDeriv (fun i => D i) u 0 = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [wordDeriv, map_zero, ih]
  funext k
  by_cases hk : k = 0
  · subst k
    rw [zeroJetOrigin, AlgHom.commutes, if_pos rfl]
    rfl
  rw [if_neg hk]
  unfold algebraicJet wordCoefficient
  refine Finset.sum_eq_zero fun u _ => ?_
  split
  · have hpos : (∑ i, k i) ≠ 0 := by
      intro h
      apply hk
      funext i
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := k)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq h)
    have h (m : ℕ) (hm : m ≠ 0) (w : Fin m → Fin d) :
        wordDeriv (fun i => D i) w (algebraMap F R a) = 0 := by
      cases m with
      | zero => exact (hm rfl).elim
      | succ m => rw [wordDeriv, Derivation.map_algebraMap, hz]
    simp only [h _ hpos u, map_zero, zero_div]
  · rfl

theorem zeroJetStep (s : R) (k : Fin d → ℕ) :
    ((∑ i, k i : ℕ) : F) * algebraicJet (fun i => D i) ev s k =
      ∑ i : Fin d, if Pi.single i 1 ≤ k then
        algebraicJet (fun i => D i) ev (D i s) (k - Pi.single i 1) else 0 := by
  have hsum (i : Fin d) (hi : Pi.single i 1 ≤ k) :
      (∑ j, k j) = (∑ j, (k - Pi.single i 1 : Fin d → ℕ) j) + 1 := by
    have h := congrArg (fun u : Fin d → ℕ => ∑ j, u j) (add_tsub_cancel_of_le hi)
    simpa [Pi.single_apply, Finset.sum_add_distrib, add_comm] using h.symm
  unfold algebraicJet wordCoefficient
  generalize hm : (∑ i, k i) = m
  cases m with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    symm
    refine Finset.sum_eq_zero fun i _ => if_neg ?_
    intro hi
    have := hsum i hi
    omega
  | succ m =>
    let e := Fin.consEquiv (fun _ : Fin (m+1) => Fin d)
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hind (u : Fin m → Fin d) :
        wordIndex ⟨m+1,e (i,u)⟩ = Pi.single i 1 + wordIndex ⟨m,u⟩ := by
      funext j
      change (∑ a : Fin (m+1), if (Fin.cons i u : Fin (m+1) → Fin d) a = j then (1 : ℕ) else 0) = _
      rw [Fin.sum_univ_succ]
      simp [wordIndex, Pi.single_apply, eq_comm]
    rw [Finset.mul_sum]
    split
    · rename_i hi
      have hm' : (∑ j, (k - Pi.single i 1 : Fin d → ℕ) j) = m := by
        have := hsum i hi
        omega
      rw [hm']
      refine Finset.sum_congr rfl fun u _ => ?_
      have he : wordIndex ⟨m+1,e (i,u)⟩ = k ↔ wordIndex ⟨m,u⟩ = k - Pi.single i 1 := by
        rw [hind]
        constructor
        · intro h
          exact add_left_cancel (h.trans (add_tsub_cancel_of_le hi).symm)
        · intro h
          rw [h, add_tsub_cancel_of_le hi]
      rw [if_congr he rfl rfl]
      split
      · change ((m+1 : ℕ) : F) * (ev (wordDeriv (fun i => D i) (Fin.cons i u) s) /
          ((m+1).factorial : F)) = _
        rw [wordDeriv_cons, Nat.factorial_succ, Nat.cast_mul]
        have hn : ((m+1 : ℕ) : F) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        field_simp
      · exact mul_zero _
    · rename_i hi
      refine Finset.sum_eq_zero fun u _ => ?_
      have hn : wordIndex ⟨m+1,e (i,u)⟩ ≠ k := fun h =>
        hi (le_self_add.trans_eq ((hind u).symm.trans h))
      rw [if_neg hn, mul_zero]

end Q484.PositiveSection
#print axioms Q484.PositiveSection.zeroJetStep

