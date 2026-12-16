import Q473Plus.Lie.FrameDenom
import Q473Plus.Lie.OrderAction
import Q473Plus.Lie.NearbyForbid
namespace Q473Plus.Lie.Nearby
open Matrix
variable {p d a : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra ℚ_[p] L]
    {V F I : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field F] [Algebra V F] [IsFractionRing V F] [Fintype I] [DecidableEq I]

theorem frame_of_gram (O : LocalIntegers p L) (S : Set (Mat d p)) (φ : O.V →+* V)
    (hp : (p : V) ≠ 0) (nonunit : ¬ IsUnit (p : V))
    (T G M : Matrix I I V) (gram : G = Tᵀ * M * T) (hd : G.det ∣ (p : V)^a)
    (x y : I → Matrix (Fin d) (Fin d) F)
    (hx : ∀ j, x j = ∑ i, T i j • y i)
    (hint : ∀ i k j, IsLocalization.IsInteger V (x i k j))
    (one : (1 : Matrix (Fin d) (Fin d) F) ∈ Submodule.span V (Set.range y))
    (P Q : Matrix (Fin d) (Fin d) F) (inv : Q * P = 1)
    (basis : columnLattice V y = Submodule.span V (Set.range (fun j => fun i => Q i j)))
    (rep : CommonRepeated (fun X : S =>
      P * (X.val.map (φ.comp (algebraMap ℤ_[p] O.V))).map (algebraMap V F) * Q)) :
    Nonempty (SplitFrame O S a) := by
  have den := frame_denominator T.det Q (columnLattice V y)
    (fun _ hw => column_integral T x y hx hint hw)
    (fun j => by rw [basis]; exact Submodule.subset_span (Set.mem_range_self j))
  have intP := frame_integral P Q (mul_eq_one_comm.mp inv) (columnLattice V y)
    (column_mem y one) basis.le
  exact ⟨{
    V := V
    F := F
    φ := φ
    hp := hp
    nonunit := nonunit
    δ := T.det
    div := (gram_index T M G _ _ gram hd).1
    P := P
    Q := Q
    integral := intP
    denominator := den
    inv := inv
    rep := rep }⟩
end Q473Plus.Lie.Nearby
