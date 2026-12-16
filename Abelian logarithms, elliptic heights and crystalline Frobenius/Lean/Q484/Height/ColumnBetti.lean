import Q484.Height.ColumnPieces
import Q484.Height.PeriodReduction
import Q484.Height.RootReduction
import Q484.Height.PureTorsion

namespace Q484.Height
open WeierstrassCurve.Affine

variable {I E A K L : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A]
  [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  (W : WeierstrassCurve.Affine K)
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
  (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
  {N p : ℕ} (hn : N ≠ 0) (hp : p ≠ 0)
  (ha : ∀ m : ℕ, m ≠ 0 → Nat.card (killedBy m (Point (W.baseChange L))) = m ^ 2)

local notation "BaseCoord" => algebraicBettiBasis W L exp Λ hexp hinj exactness

theorem column_betti (h : p ∣ N) (j : E →+ A)
    (i : (PairIndex I → Additive Lˣ) →+ A) (π : A →+ (I → Point (W.baseChange L)))
    (b : killedBy N E ≃+ TorsionCoords I N) (d : killedBy p A ≃+ TorsionCoords I p)
    (hN : ∀ z, (b z).1 = coordinateKilledBy N I (BaseCoord N hn (ha _ hn))
      (torsionProjection N π (torsionProjection N j z)))
    (hp' : ∀ z, (d z).1 = coordinateKilledBy p I (BaseCoord p hp (ha _ hp))
      (torsionProjection p π z))
    (kN : ∀ z w, torsionProjection N j z = torsionProjection N i w →
      (b z).2 = coordinateKilledBy N (PairIndex I) (canonicalBettiRoot L N hn) w)
    (kp : ∀ w, (d (torsionProjection p i w)).2 =
      coordinateKilledBy p (PairIndex I) (canonicalBettiRoot L p hp) w)
    (hex : ∀ z, torsionProjection N π z = 0 → ∃ w, torsionProjection N i w = z) :
    (∀ z, (d (columnTorsion h j z)).1 =
      fun k => (ZMod.castHom h (ZMod p) ((b z).1 k).1, ZMod.castHom h (ZMod p) ((b z).1 k).2)) ∧
    (∀ z, (b z).1 = 0 → (d (columnTorsion h j z)).2 =
      fun a => ZMod.castHom h (ZMod p) ((b z).2 a)) := by
  apply column_pieces h j i π b d _ _ _ _ hN hp' kN kp hex
  · intro z y hy
    funext k
    exact algebraicBettiBasis_reduce W L exp Λ hexp hinj exactness N hn (ha _ hn)
      p hp (ha _ hp) h ⟨z.val k,congrFun z.property k⟩ ⟨y.val k,congrFun y.property k⟩
      (congrFun hy k)
  · intro z y hy
    funext a
    have he : (⟨y.val a,congrFun y.property a⟩ : killedBy p (Additive Lˣ)) =
        columnTorsion h (AddMonoidHom.id _) ⟨z.val a,congrFun z.property a⟩ :=
      Subtype.ext (congrFun hy a).symm
    exact (congrArg (canonicalBettiRoot L p hp) he).trans
      (canonicalBettiRoot_reduce L N hn p hp h _)

end Q484.Height
