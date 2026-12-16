import Q484.Spectral.TransferPath
import Q484.Spectral.MatchingNetwork

namespace Q484.Spectral
open scoped Classical

variable {ι X Y S : Type} [Fintype ι] [DecidableEq ι] [Fintype S]

omit [DecidableEq ι] [Fintype ι] in
theorem transferWeight_prod (A : ℕ → Matrix ι ι ℂ) (R : Matrix ι X ℂ) (x : X)
    (n : ℕ) (v : Fin (n+1) → ι) :
    transferWeight A R x n v =
      (∏ i : Fin n, A i.rev.val (v i.castSucc) (v i.succ)) * R (v (Fin.last n)) x := by
  induction n with
  | zero => simp [transferWeight]
  | succ n ih =>
    rw [transferWeight, ih, Fin.prod_univ_succ, mul_assoc]
    have he (i : Fin n) : i.succ.rev.val = i.rev.val := by simp [Fin.rev]
    simp only [he, Fin.rev_zero, Fin.val_last, Fin.castSucc_zero,
      Fin.tail, Fin.succ_last]
    rfl

noncomputable def transferTensor {n : ℕ} {D E : S → Type}
    (e : (Fin (n+1) → ι) ≃ (∀ i, D i))
    (A : (∀ i, E i) → ℕ → Matrix ι ι ℂ) (R : Matrix ι X ℂ) (L : Matrix Y ι ℂ)
    (x : (∀ i, E i) → X) (y : (∀ i, E i) → Y)
    (z : ∀ i, D i × (E i × D i)) : ℂ :=
  let out := fun i => (z i).2.1
  let u := e.symm (fun i => (z i).1)
  let v := e.symm (fun i => (z i).2.2)
  L (y out) (v 0) * ((∏ i : Fin n, A out i.rev.val (u i.castSucc) (v i.succ)) *
    R (u (Fin.last n)) (x out))

theorem transferMatch {n : ℕ} {D E : S → Type} [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]
    (e : (Fin (n+1) → ι) ≃ (∀ i, D i))
    (A : (∀ i, E i) → ℕ → Matrix ι ι ℂ) (R : Matrix ι X ℂ) (L : Matrix Y ι ℂ)
    (x : (∀ i, E i) → X) (y : (∀ i, E i) → Y) (out : ∀ i, E i) :
    contractSites (matchingMaps D E) (transferTensor e A R L x y) out =
      (L * gaugeProduct (A out) n * R) (y out) (x out) := by
  rw [matchingNetwork, transferPathEndpoints]
  refine Fintype.sum_equiv e.symm _ _ fun v => ?_
  rw [transferWeight_prod]
  rfl

end Q484.Spectral
