import Q484.Spectral.TransferMatch
import Q484.Spectral.DiagonalProduct
import Q484.Spectral.ContractCompose

namespace Q484.Spectral
open scoped Classical

variable {ι X Y S : Type} {n : ℕ} {D E : S → Type}

noncomputable def transferFactor
    (e : (Fin (n+1) → ι) ≃ (∀ i, D i))
    (A : (∀ i, E i) → ℕ → Matrix ι ι ℂ) (R : Matrix ι X ℂ) (L : Matrix Y ι ℂ)
    (x : (∀ i, E i) → X) (y : (∀ i, E i) → Y)
    (j : Fin n ⊕ Bool) (z : ∀ i, D i × (E i × D i)) : ℂ :=
  let out := fun i => (z i).2.1
  let u := e.symm (fun i => (z i).1)
  let v := e.symm (fun i => (z i).2.2)
  match j with
  | .inl i => A out i.rev.val (u i.castSucc) (v i.succ)
  | .inr false => R (u (Fin.last n)) (x out)
  | .inr true => L (y out) (v 0)

theorem transferFactorProduct
    (e : (Fin (n+1) → ι) ≃ (∀ i, D i))
    (A : (∀ i, E i) → ℕ → Matrix ι ι ℂ) (R : Matrix ι X ℂ) (L : Matrix Y ι ℂ)
    (x : (∀ i, E i) → X) (y : (∀ i, E i) → Y) (z : ∀ i, D i × (E i × D i)) :
    ∏ j, transferFactor e A R L x y j z = transferTensor e A R L x y z := by
  rw [Fintype.prod_sum_type, Fintype.prod_bool]
  simp only [transferFactor, transferTensor]
  ring

theorem transferFactorRestriction [Fintype S] [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]
    (e : (Fin (n+1) → ι) ≃ (∀ i, D i))
    (A : (∀ i, E i) → ℕ → Matrix ι ι ℂ) (R : Matrix ι X ℂ) (L : Matrix Y ι ℂ)
    (x : (∀ i, E i) → X) (y : (∀ i, E i) → Y) :
    contractSites (diagonalProductMap (Fin n ⊕ Bool) (fun i => D i × (E i × D i)))
      (siteProduct (d := fun _ i => D i × (E i × D i)) (transferFactor e A R L x y)) =
      transferTensor e A R L x y := by
  funext z
  unfold contractSites
  rw [Finset.sum_eq_single (fun i (_ : Fin n ⊕ Bool) => z i)]
  · simpa [diagonalProductMap, siteProduct] using transferFactorProduct e A R L x y z
  · intro v _ hv
    obtain ⟨i, hi⟩ := not_forall.mp (mt funext hv)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [diagonalProductMap, hi]), zero_mul]
  · simp

theorem transferFactorMatch [Fintype S] [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]
    [Fintype ι] [DecidableEq ι]
    (e : (Fin (n+1) → ι) ≃ (∀ i, D i))
    (A : (∀ i, E i) → ℕ → Matrix ι ι ℂ) (R : Matrix ι X ℂ) (L : Matrix Y ι ℂ)
    (x : (∀ i, E i) → X) (y : (∀ i, E i) → Y) (out : ∀ i, E i) :
    contractSites (fun i => matchingMaps D E i *
        diagonalProductMap (Fin n ⊕ Bool) (fun i => D i × (E i × D i)) i)
      (siteProduct (d := fun _ i => D i × (E i × D i)) (transferFactor e A R L x y)) out =
      (L * gaugeProduct (A out) n * R) (y out) (x out) := by
  rw [← contractSites_comp, transferFactorRestriction, transferMatch]

end Q484.Spectral
