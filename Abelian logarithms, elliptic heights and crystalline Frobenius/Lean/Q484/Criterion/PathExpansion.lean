import Q484.Criterion.PathEntry
import Q484.Spectral.GaugeChain

namespace Q484.Criterion
open MvPolynomial
noncomputable section

variable {I H X₀ Y : Type} [Fintype I] [DecidableEq I] [Fintype H]

abbrev StationPath (s : ℕ) (I H : Type) := (Fin (s+1) → I) × (Fin s → H)

def stationProduct {K : Type} [Semiring K] (A : ℕ → Matrix I I K) : ℕ → Matrix I I K
  | 0 => 1
  | n+1 => A n * stationProduct A n

theorem stationProduct_gaugeProduct {K : Type} [Field K]
    (A : ℕ → Matrix I I K) (s : ℕ) :
    stationProduct A s = Q484.Spectral.gaugeProduct A s := by
  induction s with
  | zero => rfl
  | succ n ih => rw [stationProduct, Q484.Spectral.gaugeProduct, ih]

variable {K : Type} [CommSemiring K]

omit [DecidableEq I] in
private theorem stationSum {n : ℕ} (f : (Fin (n+1) → I) → K) :
    ∑ v, f v = ∑ u : I, ∑ v : Fin n → I, f (Fin.cons u v) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => I)
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem stationInternal (A : ℕ → Matrix I I K) (R : Matrix I X₀ K)
    (x : X₀) (s : ℕ) (u : I) :
    (stationProduct A s * R) u x =
      ∑ v : Fin s → I, (∏ i : Fin s,
        A i.rev.val ((Fin.cons u v : Fin (s+1) → I) i.castSucc) (v i)) * R ((Fin.cons u v : Fin (s+1) → I) (Fin.last s)) x := by
  induction s generalizing u with
  | zero => simp [stationProduct]
  | succ n ih =>
    rw [stationProduct, Matrix.mul_assoc, Matrix.mul_apply, stationSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fin.prod_univ_succ, mul_assoc]

    simp

theorem stationExpansion (A : ℕ → Matrix I H K) (B : ℕ → Matrix H I K)
    (R : Matrix I X₀ K) (L : Matrix Y I K) (x : X₀) (y : Y) (s : ℕ) :
    (L * stationProduct (fun k => A k * B k) s * R) y x =
    ∑ p : StationPath s I H, L y (p.1 0) * R (p.1 (Fin.last s)) x *
      ∏ i : Fin s, A i.rev.val (p.1 i.castSucc) (p.2 i) *
        B i.rev.val (p.2 i) (p.1 i.succ) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, stationSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [stationInternal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Fin.cons_zero, Fin.cons_succ, Matrix.mul_apply]
  rw [Fintype.prod_sum, ← Finset.mul_sum]
  ac_rfl

variable {T J σ : Type} {s : ℕ}

theorem station_pathEntry
    (A : T → J → ℕ → Matrix I H σ) (B : T → J → ℕ → Matrix H I σ)
    (R : T → Matrix I X₀ σ) (L : T → Matrix Y I σ)
    (x : J → X₀) (y : J → Y) (k : T) (j : J) (s : ℕ) :
    pathEntry
      (fun k j (p : StationPath s I H) => L k (y j) (p.1 0))
      (fun k j p => R k (p.1 (Fin.last s)) (x j))
      (fun k j p (i : Fin s) => A k j i.rev.val (p.1 i.castSucc) (p.2 i))
      (fun k j p i => B k j i.rev.val (p.2 i) (p.1 i.succ)) k j =
    let var : σ → MvPolynomial (T ⊕ σ) ℤ := fun a => X (.inr a)
    ((L k).map var * stationProduct
      (fun i => (A k j i).map var * (B k j i).map var) s * (R k).map var) (y j) (x j) := by
  let var : σ → MvPolynomial (T ⊕ σ) ℤ := fun a => X (.inr a)
  exact (stationExpansion (fun i => (A k j i).map var) (fun i => (B k j i).map var)
    ((R k).map var) ((L k).map var) (x j) (y j) s).symm

end
end Q484.Criterion
