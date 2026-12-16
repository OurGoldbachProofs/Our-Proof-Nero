import Q484.JointCrystal.CurvePureDouble

import Q484.Height.ColumnAction
import Q484.Height.ColumnPure
import Q484.Height.ColumnImage
namespace Q484.JointCrystal
open Q484.Height
open Q484.Readout Q484.Crystal Q484.Stopping Q484.Upper

section
variable {E E₀ I G : Type} [AddCommGroup E₀] [AddCommGroup E] [LinearOrder I] [Group G] [DistribMulAction G E] [DistribMulAction G E₀]
  {N p : ℕ} [NeZero N]
  (ρ : G →* (MOneCoords I (ZMod N) ≃ₗ[ZMod N] MOneCoords I (ZMod N)))
  (b₀ : killedBy N E₀ ≃+ ZMod N × ZMod N) (b : killedBy N E ≃+ ZMod N × ZMod N)

theorem curve_column_pure (h : p ∣ N) (g : G)
    (fix₀ : ∀ z : killedBy N E₀, (N/p) • (g • z.val) = (N/p) • z.val)
    (fix : ∀ z : killedBy N E, (N/p) • (g • z.val) = (N/p) • z.val)
    (x : Col I (PairIndex I) → ZMod N) :
    (splitPureCopies I (ZMod p)
      (residueMap _ h (columnProduct ρ (doublePure N b₀ b) g x))).2 =
    (splitPureCopies I (ZMod p) (residueMap _ h x)).2 := by
  have he := columnProduct_snd ρ (doublePure N b₀ b) g x
  let X := (splitPureCopies I (ZMod N) x).2
  apply Prod.ext
  · ext i j
    exact (congrArg (fun z : PureCopies (ZMod N) => ZMod.castHom h (ZMod p) (z.1 i j))
      he).trans (pureBlock_mod N b₀ h g fix₀ X.1 i j)
  · ext i j
    exact (congrArg (fun z : PureCopies (ZMod N) => ZMod.castHom h (ZMod p) (z.2 i j))
      he).trans (pureBlock_mod N b h g fix X.2 i j)

end

variable {E A G Γ I : Type} [AddCommGroup E] [AddCommGroup A]
  [Group G] [Group Γ] [DistribMulAction G E] [DistribMulAction Γ A]
  [LinearOrder I] [Fintype I] {p N : ℕ}

variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  [Fact p.Prime] [NeZero N]

theorem curve_concrete_column_image {Y Y₀ : Type} [AddCommGroup Y₀] [DistribMulAction G Y₀] [AddCommGroup Y] [DistribMulAction G Y]
    (k : ℕ) (h : p ∣ N) (β₀ : killedBy N Y₀ ≃+ ZMod N × ZMod N) (β : killedBy N Y ≃+ ZMod N × ZMod N)
    (n : ℤ) (hn : (n : ZMod p) ≠ 0) (j : E →+ A) (P : E) (R : A) (hr : j (n • P) = R)
    (fixed : ∀ g : G, g • P = P) (fixedN : ∀ g : G, g • (n • P) = n • P) (base : ∀ g : Γ, g • R = R)
    (restrict : Γ → G) (comm : ∀ γ y, j (restrict γ • y) = γ • j y)
    (e : ZMod p) (Q : E) (q : A) (hQ : N • Q = P) (hq : p • q = R)
    (hc : (N / p) • j (n • Q) = q)
    (b : killedBy N E ≃+ TorsionCoords I N) (d : killedBy p A ≃+ TorsionCoords I p)
    (hd : ∀ z, d (columnTorsion h j z) =
      (fun i => (ZMod.castHom h (ZMod p) ((b z).1 i).1, ZMod.castHom h (ZMod p) ((b z).1 i).2),
       fun a => ZMod.castHom h (ZMod p) ((b z).2 a)))
    (fix₂ : ∀ γ, ∀ z : killedBy N Y₀, (N/p) • (restrict γ • z.val) = (N/p) • z.val)
    (fix : ∀ γ, ∀ z : killedBy N Y, (N/p) • (restrict γ • z.val) = (N/p) • z.val)
    (q₀ : A) (hq₀ : p • q₀ = R) (d₀ : killedBy p A ≃+ TorsionCoords I p)
    (sameBase : ∀ t, (d t).1 = (d₀ t).1)
    (sameTorus : ∀ t, (d₀ t).1 = 0 → (d t).2 = (d₀ t).2)
    (full : ∀ u c, ∃ γ : Γ, ∀ z, withPureCopies
      (markedInBasis p R base (mOneBasis p R q₀ hq₀ d₀)) γ z = heisenberg e (n : ZMod p) u c z)
    (u : I → ZMod p × ZMod p) (c : PairIndex I → ZMod p) :
    ∃ g : G, ∀ x, reduceRepresentation h (wordRepresentation k (columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β))) g x =
      (Matrix.of fun i j : MarkWord I (PairIndex I) k =>
        ∏ t, markFieldMatrix (fun a : PairIndex I => a.val.1) (fun a => a.val.2)
          e (n : ZMod p) u c (i t) (j t)).mulVec x := by
  have hs : N • (n • Q) = n • P := by rw [smul_comm N n,hQ]
  exact column_image k h (columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β))
    n hn j (n • P) R hr fixedN base restrict comm e (n • Q) q hs hq hc b d hd
    (fun γ => column_action N P Q hQ b fixed (doublePure N β₀ β) n hs fixedN (restrict γ))
    (fun γ => curve_column_pure (columnLinear N P Q hQ fixed b) β₀ β h (restrict γ) (fix₂ γ) (fix γ))
    q₀ hq₀ d₀ sameBase sameTorus full u c

end Q484.JointCrystal
