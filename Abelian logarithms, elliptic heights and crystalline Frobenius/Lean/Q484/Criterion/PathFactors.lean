import Q484.Criterion.PathExpansion

namespace Q484.Criterion
open MvPolynomial Q484.Spectral

variable {I H X₀ Y T J σ : Type} [Fintype I] [DecidableEq I] [Fintype H]
    (A : T → J → ℕ → Matrix I H σ) (B : T → J → ℕ → Matrix H I σ)
    (R : T → Matrix I X₀ σ) (L : T → Matrix Y I σ)
    (x : J → X₀) (y : J → Y) (k : T) (j : J) (s : ℕ)

theorem station_path_sum (z : σ → ℂ) :
    (∑ p : StationPath s I H, z (L k (y j) (p.1 0)) * z (R k (p.1 (Fin.last s)) (x j)) *
      ∏ i : Fin s, z (A k j i.rev.val (p.1 i.castSucc) (p.2 i)) *
        z (B k j i.rev.val (p.2 i) (p.1 i.succ))) =
    ((L k).map z * gaugeProduct (fun i => (A k j i).map z * (B k j i).map z)
      s * (R k).map z) (y j) (x j) := by
  rw [← stationProduct_gaugeProduct]
  exact (stationExpansion (fun i => (A k j i).map z) (fun i => (B k j i).map z)
    ((R k).map z) ((L k).map z) (x j) (y j) s).symm

theorem station_pathEntry_map (f : MvPolynomial (T ⊕ σ) ℤ →+* ℂ) :
    f (pathEntry
      (fun k j (p : StationPath s I H) => L k (y j) (p.1 0))
      (fun k j p => R k (p.1 (Fin.last s)) (x j))
      (fun k j p (i : Fin s) => A k j i.rev.val (p.1 i.castSucc) (p.2 i))
      (fun k j p i => B k j i.rev.val (p.2 i) (p.1 i.succ)) k j) =
    let var : σ → ℂ := fun a => f (X (.inr a))
    ((L k).map var * gaugeProduct
      (fun i => (A k j i).map var * (B k j i).map var) s * (R k).map var) (y j) (x j) := by
  simp only [pathEntry, map_sum, map_prod, map_mul]
  exact station_path_sum A B R L x y k j s (fun a => f (X (.inr a)))

end Q484.Criterion
