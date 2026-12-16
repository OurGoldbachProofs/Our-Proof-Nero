import Q473Plus.CoinvariantOrder

namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact

variable {p m : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem finite_from_index (A : AbelianVariety K) (E : LayerCoordinates p (Fin m) A.Points)
    (tors : ∀ k : ℕ, 0 < k → Finite (division A.Points k))
    (h : ℕ) (finite :
    (integralCoinvariants (LayerCoordinates.representation (Gal K) E).range h).toAddSubgroup.index ≠ 0) :
    Finite (PrimaryTower A p h) := by
  let S := integralCoinvariants (LayerCoordinates.representation (Gal K) E).range h
  let k := S.toAddSubgroup.index
  have hk : 0 < k := Nat.pos_of_ne_zero finite
  have bound (x : PrimaryTower A p h) : k • x.val.val.val = 0 := by
    obtain ⟨n,hn⟩ := x.val.property
    let y : killedBy A.Points p (n+1) := ⟨x.val.val.val,by
      change (p^(n+1)) • x.val.val.val = 0
      rw [pow_succ',mul_smul,show (p^n) • x.val.val.val = 0 from
        congrArg (fun z : SolTorsion A => z.val) hn,smul_zero]⟩
    have hy : y ∈ divisionLayers A p (n+1) h := x.property
    rw [divisionLayers_eq A hp.out] at hy
    let z : pointFixed (Gal K) A.Points p (n+1) h := ⟨y,hy⟩
    letI : Module ℤ_[p] (ZMod (p^(n+1))) := Module.compHom _ (PadicInt.toZModPow (n+1))
    let q := integralPointQuotientEquiv (Gal K) E (n+1) (Nat.succ_pos n) h
    have hz : k • z = 0 := by
      apply q.injective
      rw [map_nsmul,map_zero]
      apply LinearMap.ext
      intro t
      have ht : k • t = 0 := by
        letI : Finite ((Fin m → ℤ_[p]) ⧸ S) := Nat.finite_of_card_ne_zero finite
        exact card_nsmul_eq_zero'
      change k • q z t = 0
      rw [← map_nsmul,ht,map_zero]
    exact congrArg (fun a : pointFixed (Gal K) A.Points p (n+1) h => a.val.val) hz
  letI : Finite (division A.Points k) := tors k hk
  exact Finite.of_injective (fun x : PrimaryTower A p h =>
    (⟨x.val.val.val,bound x⟩ : division A.Points k)) (by
      intro x y he
      exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : division A.Points k => z.val) he))))

end Q473Plus

