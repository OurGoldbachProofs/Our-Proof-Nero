import Q473Plus.Lie.OrderFrame
import Q473Plus.Lie.UnitExpansion
import Q473Plus.Lie.UnitOrder
import Q473Plus.Lie.StableTrace
namespace Q473Plus.Lie.Nearby
open Matrix
variable {p d a : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra ℚ_[p] L]
    {V F J : Type} [CommRing V] [IsDomain V] [ValuationRing V] [IsPrincipalIdealRing V]
    [Field F] [Algebra V F] [IsFractionRing V F] [Fintype J] [DecidableEq J] {s : J → ℕ}

theorem units_frame (O : LocalIntegers p L) (S : Set (Mat d p)) (φ : O.V →+* V)
    (hp : (p : V) ≠ 0) (nonunit : ¬ IsUnit (p : V))
    (D : ∀ i, Fin (s i) → Fin (s i) → Matrix (Fin d) (Fin d) F)
    (z : ∀ i, Fin (s i))
    (mul : ∀ i u v w, D i u v * D i v w = D i u w)
    (off : ∀ i j, i ≠ j → ∀ u v w k, D i u v * D j w k = 0)
    (cross : ∀ i u v w k, v ≠ w → D i u v * D i w k = 0)
    (diag : (∑ i, ∑ u, D i u u) = 1)
    (nz : ∀ i u, D i u u ≠ 0)
    (G : Matrix (Σ i, Fin (s i) × Fin (s i)) (Σ i, Fin (s i) × Fin (s i)) V)
    (hd : G.det ∣ (p : V)^a)
    (x : (Σ i, Fin (s i) × Fin (s i)) → Matrix (Fin d) (Fin d) F)
    (hx : ∀ j, x j ∈ Submodule.span V (Set.range (unitsFamily D)))
    (hint : ∀ i k j, IsLocalization.IsInteger V (x i k j))
    (hg : ∀ i j, algebraMap V F (G i j) = Matrix.trace (x i * x j))
    (noRank : ∀ u v : Fin d → F, vecMulVec u v ∈ Submodule.span F (Set.range (unitsFamily D)) →
      vecMulVec u v = 0)
    (mem : ∀ t : S, (t.val.map (φ.comp (algebraMap ℤ_[p] O.V))).map (algebraMap V F) ∈
      Submodule.span F (Set.range (unitsFamily D))) : Nonempty (SplitFrame O S a) := by
  have ex := fun j => (Submodule.mem_span_range_iff_exists_fun V).mp (hx j)
  choose c hc using ex
  let T := Matrix.of (fun i j => c j i)
  let E := fun i u v => Matrix.toLin' (D i u v)
  have mul' : ∀ i u v w, E i u v * E i v w = E i u w := by
    intro i u v w
    exact (Matrix.toLin'_mul _ _).symm.trans (congrArg Matrix.toLin' (mul i u v w))
  have off' : ∀ i j, i ≠ j → ∀ u v w k, E i u v * E j w k = 0 := by
    intro i j h u v w k
    exact (Matrix.toLin'_mul _ _).symm.trans ((congrArg Matrix.toLin' (off i j h u v w k)).trans (map_zero _))
  have cross' : ∀ i u v w k, v ≠ w → E i u v * E i w k = 0 := by
    intro i u v w k h
    exact (Matrix.toLin'_mul _ _).symm.trans ((congrArg Matrix.toLin' (cross i u v w k h)).trans (map_zero _))
  have diag' : (∑ i, ∑ u, E i u u) = 1 := by
    simp only [E,← map_sum,diag,Matrix.toLin'_one]
    rfl
  have one := units_one (V := V) D diag
  have closed := units_closed (V := V) D mul off cross
  obtain ⟨C,act⟩ := unit_expansion E z mul' off' cross' D (fun _ _ _ _ => rfl)
    (fun t : S => (t.val.map (φ.comp (algebraMap ℤ_[p] O.V))).map (algebraMap V F)) mem
  exact order_frame O S φ hp nonunit T G hd x (unitsFamily D) (fun j => (hc j).symm)
    hint hg (order_trace _ one closed) one closed E z mul' off' cross' diag' D
    (units_mem D) (fun _ _ _ _ => rfl) nz _ (fun i u => units_mem D i u u) noRank C act
end Q473Plus.Lie.Nearby
