import Q473Plus.Lie.RepeatedFrame
import Q473Plus.Lie.FrameOfGram
import Q473Plus.Lie.OrderStable
import Q473Plus.Lie.GramTrace
namespace Q473Plus.Lie.Nearby
open Matrix
variable {p d a : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra ℚ_[p] L]
    {V F I J : Type} [CommRing V] [IsDomain V] [ValuationRing V] [IsPrincipalIdealRing V]
    [Field F] [Algebra V F] [IsFractionRing V F] [Fintype I] [DecidableEq I]
    [Fintype J] {s : J → ℕ}

theorem order_frame (O : LocalIntegers p L) (S : Set (Mat d p)) (φ : O.V →+* V)
    (hp : (p : V) ≠ 0) (nonunit : ¬ IsUnit (p : V))
    (T G : Matrix I I V) (hd : G.det ∣ (p : V)^a)
    (x y : I → Matrix (Fin d) (Fin d) F)
    (hx : ∀ j, x j = ∑ i, T i j • y i)
    (hint : ∀ i k j, IsLocalization.IsInteger V (x i k j))
    (hg : ∀ i j, algebraMap V F (G i j) = Matrix.trace (x i * x j))
    (hm : ∀ i j, IsLocalization.IsInteger V (Matrix.trace (y i * y j)))
    (one : (1 : Matrix (Fin d) (Fin d) F) ∈ Submodule.span V (Set.range y))
    (closed : ∀ A ∈ Submodule.span V (Set.range y), ∀ B ∈ Submodule.span V (Set.range y),
      A * B ∈ Submodule.span V (Set.range y))
    (E : ∀ i, Fin (s i) → Fin (s i) → Module.End F (Fin d → F))
    (z : ∀ i, Fin (s i))
    (mul : ∀ i u v w, E i u v * E i v w = E i u w)
    (off : ∀ i j, i ≠ j → ∀ u v w k, E i u v * E j w k = 0)
    (cross : ∀ i u v w k, v ≠ w → E i u v * E i w k = 0)
    (diag : (∑ i, ∑ u, E i u u) = 1)
    (D : ∀ i, Fin (s i) → Fin (s i) → Matrix (Fin d) (Fin d) F)
    (em : ∀ i u v, D i u v ∈ Submodule.span V (Set.range y))
    (proj : ∀ i u v w, D i u v *ᵥ w = E i u v w)
    (nz : ∀ i u, D i u u ≠ 0)
    (A : Set (Matrix (Fin d) (Fin d) F))
    (mem : ∀ i u, D i u u ∈ A)
    (noRank : ∀ u v : Fin d → F, vecMulVec u v ∈ A → vecMulVec u v = 0)
    (C : ∀ i, S → Matrix (Fin (s i)) (Fin (s i)) F)
    (act : ∀ i b (t : S) v,
      (t.val.map (φ.comp (algebraMap ℤ_[p] O.V))).map (algebraMap V F) *ᵥ (E i b (z i) v) =
        ∑ k, C i t k b • E i k (z i) v) : Nonempty (SplitFrame O S a) := by
  obtain ⟨M,hM⟩ := integral_gram y hm
  have gram := gram_trace T G M x y hx hg hM
  have stable : ∀ i u v w, w ∈ columnLattice V y → E i u v w ∈ columnLattice V y := by
    intro i u v w hw
    rw [← proj]
    exact column_stable y closed (em i u v) hw
  obtain ⟨P,Q,inv,basis,rep⟩ := repeated_frame (columnLattice V y) (column_fg y)
    (standard_mem y one) E z mul off cross diag stable A noRank (fun i u => D i u u) mem nz
    (fun i u => proj i u u) (fun t : S =>
      (t.val.map (φ.comp (algebraMap ℤ_[p] O.V))).map (algebraMap V F)) C act
  exact frame_of_gram O S φ hp nonunit T G M gram hd x y hx hint one P Q inv basis rep
end Q473Plus.Lie.Nearby
