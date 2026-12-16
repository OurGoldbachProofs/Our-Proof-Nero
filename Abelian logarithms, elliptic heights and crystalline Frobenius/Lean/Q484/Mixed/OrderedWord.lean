import Q484.Mixed.ExplicitMulti
import Q484.Mixed.WordCard
import Q484.Readout.AlgebraicJet

namespace Q484.Mixed
open Q484.Readout
open scoped Classical

variable {K R F : Type} [Field K] [CommRing R] [Algebra K R]
    [Field F] [CharZero F] [Algebra K F] {d m : ℕ}

private theorem prepend_zero_word (D : Fin (d+1) → R → R)
    (w : Fin m → Fin (d+1)) (n : ℕ) :
    ∃ l : ℕ, ∃ a : Fin l → Fin (d+1),
      wordIndex ⟨l,a⟩ 0 = n + wordIndex ⟨m,w⟩ 0 ∧
      (∀ i : Fin d, wordIndex ⟨l,a⟩ i.succ = wordIndex ⟨m,w⟩ i.succ) ∧
      ∀ s, wordDeriv D a s = wordDeriv D w ((D 0)^[n] s) := by
  induction n with
  | zero => exact ⟨m,w,by simp,fun _ => rfl,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨l,a,ha,hi,hs⟩ := ih
    refine ⟨l+1,Fin.cons 0 a,?_,?_,?_⟩
    · simp only [wordIndex, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        ite_true] at ha ⊢
      omega
    · intro i
      simp only [wordIndex, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        show (0 : Fin (d+1)) ≠ i.succ from (Fin.succ_ne_zero i).symm, ite_false, zero_add]
      exact hi i
    · intro s
      rw [wordDeriv_cons, hs, Function.iterate_succ_apply]

omit [CommRing R] in
private theorem word_shift (D : Fin (d+1) → R → R) (w : Fin m → Fin d) (s : R) :
    wordDeriv D (fun i => (w i).succ) s = wordDeriv (fun i => D i.succ) w s := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [wordDeriv, wordDeriv]
    exact ih (Fin.tail w) _

private theorem word_scale (D : Fin d → R → R)
    (hD : ∀ i (c : K) s, D i (algebraMap K R c * s) = algebraMap K R c * D i s)
    (w : Fin m → Fin d) (c : K) (s : R) :
    wordDeriv D w (algebraMap K R c * s) = algebraMap K R c * wordDeriv D w s := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [wordDeriv, hD, wordDeriv]
    exact ih (Fin.tail w) _

private theorem ordered_word (D : Fin d → R → R)
    (hD : ∀ i (c : K) s, D i (algebraMap K R c * s) = algebraMap K R c * D i s)
    (k : Fin d → ℕ) (s : R) :
    ∃ m : ℕ, ∃ w : Fin m → Fin d, wordIndex ⟨m,w⟩ = k ∧
      orderedDeriv (fun i n a => algebraMap K R (n.factorial : K)⁻¹ * (D i)^[n] a) k s =
        algebraMap K R ((∏ i, (k i).factorial : ℕ) : K)⁻¹ * wordDeriv D w s := by
  induction d generalizing s with
  | zero =>
    refine ⟨0,Fin.elim0,funext (fun i => Fin.elim0 i),?_⟩
    simp [orderedDeriv, wordDeriv]
  | succ d ih =>
    obtain ⟨m,w,hw,he⟩ := ih (fun i => D i.succ) (fun i => hD i.succ)
      (fun i => k i.succ) (algebraMap K R ((k 0).factorial : K)⁻¹ * (D 0)^[k 0] s)
    obtain ⟨l,a,ha,hi,hs⟩ := prepend_zero_word D (fun i => (w i).succ) (k 0)
    refine ⟨l,a,?_,?_⟩
    · funext i
      cases i using Fin.cases with
      | zero => rw [ha]; simp [wordIndex]
      | succ i =>
        rw [hi]
        simpa [wordIndex] using congrFun hw i
    · rw [orderedDeriv, he, word_scale _ (fun i => hD i.succ), hs, word_shift,
        Fin.prod_univ_succ, Nat.cast_mul, mul_inv_rev, map_mul, mul_assoc]

set_option maxHeartbeats 800000 in
theorem orderedDeriv_algebraicJet (D : Fin d → R → R)
    (hD : ∀ i (c : K) s, D i (algebraMap K R c * s) = algebraMap K R c * D i s)
    (ev : R →ₐ[K] F) (s : R)
    (hs : ∀ {m : ℕ} (w w' : Fin m → Fin d), wordIndex ⟨m,w⟩ = wordIndex ⟨m,w'⟩ →
      ev (wordDeriv D w s) = ev (wordDeriv D w' s)) (k : Fin d → ℕ) :
    ev (orderedDeriv (fun i n a => algebraMap K R (n.factorial : K)⁻¹ * (D i)^[n] a) k s) =
      algebraicJet D ev s k := by
  obtain ⟨m,w,hw,he⟩ := ordered_word D hD k s
  have hm : m = ∑ i, k i := by rw [← hw, wordIndex_sum]
  subst m
  rw [he, map_mul, ev.commutes, map_inv₀, map_natCast, algebraicJet, wordCoefficient,
    ← Finset.sum_filter]
  let S := Finset.univ.filter (fun u : Fin (∑ i, k i) → Fin d => wordIndex ⟨_,u⟩ = k)
  have hc : (S.card : F) * ((∏ i, (k i).factorial : ℕ) : F) =
      ((∑ i, k i).factorial : F) := by
    rw [← Nat.cast_mul, word_card k]
  have hn : ((∑ i, k i).factorial : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  symm
  calc
    _ = ∑ _u ∈ S, ev (wordDeriv D w s) / ((∑ i, k i).factorial : F) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [hs u w ((Finset.mem_filter.mp hu).2.trans hw.symm)]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_eq_iff hn, ← hc]
      have hp : ((∏ i, (k i).factorial : ℕ) : F) ≠ 0 :=
        right_ne_zero_of_mul (hc.trans_ne hn)
      field_simp

theorem derivation_algebraicJet (D : Fin d → Derivation K R R)
    (ev : R →ₐ[K] F) (s : R)
    (hs : ∀ {m : ℕ} (w w' : Fin m → Fin d), wordIndex ⟨m,w⟩ = wordIndex ⟨m,w'⟩ →
      ev (wordDeriv (fun i => D i) w s) = ev (wordDeriv (fun i => D i) w' s))
    (k : Fin d → ℕ) :
    ev (orderedDeriv (fun i n a => algebraMap K R (n.factorial : K)⁻¹ * (D i)^[n] a) k s) =
      algebraicJet (fun i => D i) ev s k := by
  refine orderedDeriv_algebraicJet (fun i => D i) ?_ ev s hs k
  intro i c a
  simpa only [Algebra.smul_def] using (D i).map_smul c a

end Q484.Mixed
