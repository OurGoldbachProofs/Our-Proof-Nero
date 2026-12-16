import Q484.Rank.CounterTwist
import Q484.Rank.CounterStructural
import Q484.Rank.NonTorsionLog
import Q484.Curve.EllipticScalarLog
import Q484.Curve.EllipticCoordinates

namespace Q484.Rank
open Q484.Curve Q484.Geometry CategoryTheory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve Ω)

set_option maxHeartbeats 1400000 in
theorem counter_geometry [DecidableEq Ω] (nl : CounterNagellLutz)
    (E : AbelianVariety ℚ) (c : EllipticCoordinates E)
    (hi : ellipticCM algebraicI algebraicI_sq ∈ geometricEllipticEnd E (c.t Ω)) :
    ∃ P Q : (powerBaseObject E).points,
      (∀ a b : ℤ, a • (P,Q) + b • (Q,-P) = 0 → a = 0 ∧ b = 0) ∧
      ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
        [CompleteSpace L] [Algebra Ω L] [NormedAlgebra ℚ_[p] L]
        (C : (powerBaseObject E).parameters (Fin 1)), (powerBaseObject E).goodParameters C →
        ∀ log : (powerBaseObject E).points →+ (Fin 1 → L),
          (powerBaseObject E).normalizedLog p C log →
          (counterMatrix (log P 0) (log Q 0)).rank = 1 ∧
          structuralRank ℚ (counterMatrix (log P 0) (log Q 0)) = 2 ∧
          LinearIndependent ℚ ![log P 0,log Q 0] := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (5 : Ω) (by decide : 0 < 2)
  let x : GeoPoints := counterTwist r hr counterP
  let J := ellipticCM algebraicI algebraicI_sq
  let e : GeoPoints ≃+ (powerBaseObject E).points := (c.t Ω).symm.trans (extendedPoints E)
  have hinf : ∀ n : ℤ, n • x = 0 → n = 0 := counterTwist_infinite r hr nl
  have hj : ∀ z, J (J z) = -z := ellipticCM_square algebraicI algebraicI_sq
  refine ⟨e x,e (J x),fun a b h => ?_,?_⟩
  · apply counter_point_independence x J (hj x) hinf a b
    apply e.injective
    rw [map_add, map_zsmul, map_zsmul, map_zero]
    exact congrArg Prod.fst h
  intro p hp L hL hchar hcomplete halg hnorm C hC log hn
  obtain ⟨a,ha⟩ := ellipticScalarLog E (c.t Ω) hi C hC p log hn
  have hs (z : GeoPoints) : log (e (J z)) 0 = a * log (e z) 0 := ha z
  have hu : log (e x) 0 ≠ 0 := by
    intro hz
    apply nonTorsionLog _ p C hC log hn (e x) (fun m hm => hinf m (e.injective (by
      rw [map_zsmul, map_zero, hm])))
    funext i
    rw [Subsingleton.elim i 0]
    exact hz
  have hsquare : a ^ 2 = -1 := by
    have h := hs (J x)
    rw [hj, map_neg, map_neg, Pi.neg_apply, hs x] at h
    apply mul_right_cancel₀ hu
    rw [sq, mul_assoc, neg_one_mul, ← h]
  rw [hs x]
  have hli := counter_linearIndependent hu hsquare
  exact ⟨counter_rank_one hu hsquare, counter_structural _ _ hli, hli⟩

end
end Q484.Rank

