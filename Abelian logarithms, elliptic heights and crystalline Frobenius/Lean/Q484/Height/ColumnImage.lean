import Q484.Height.WordImage
import Q484.Height.SameImage
import Q484.Height.ColumnReduction

namespace Q484.Height
open Q484.Readout Q484.Crystal Q484.Stopping Q484.Upper

variable {E A G Γ I : Type} [AddCommGroup E] [AddCommGroup A]
  [Group G] [Group Γ] [DistribMulAction G E] [DistribMulAction Γ A]
  [LinearOrder I] [Fintype I] {p N : ℕ}

variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  [Fact p.Prime]

theorem column_image (k : ℕ) (h : p ∣ N) (σ : G →* CoordinateAut (Col I (PairIndex I)) N)
    (n : ℤ) (hn : (n : ZMod p) ≠ 0) (j : E →+ A) (P : E) (R : A) (hr : j P = R)
    (fixed : ∀ g : G, g • P = P) (base : ∀ g : Γ, g • R = R)
    (restrict : Γ → G) (comm : ∀ γ y, j (restrict γ • y) = γ • j y)
    (e : ZMod p) (Q : E) (q : A) (hQ : N • Q = P) (hq : p • q = R)
    (hc : (N / p) • j Q = q)
    (b : killedBy N E ≃+ TorsionCoords I N) (d : killedBy p A ≃+ TorsionCoords I p)
    (hd : ∀ z, d (columnTorsion h j z) =
      (fun i => (ZMod.castHom h (ZMod p) ((b z).1 i).1, ZMod.castHom h (ZMod p) ((b z).1 i).2),
       fun a => ZMod.castHom h (ZMod p) ((b z).2 a)))
    (act : ∀ γ x, columnEncode n P Q hQ b (σ (restrict γ) x) =
      markedTranslate N P fixed (restrict γ) (columnEncode n P Q hQ b x))
    (pure : ∀ γ x,
      (splitPureCopies I (ZMod p) (residueMap _ h (σ (restrict γ) x))).2 =
        (splitPureCopies I (ZMod p) (residueMap _ h x)).2)
    (q₀ : A) (hq₀ : p • q₀ = R) (d₀ : killedBy p A ≃+ TorsionCoords I p)
    (sameBase : ∀ t, (d t).1 = (d₀ t).1)
    (sameTorus : ∀ t, (d₀ t).1 = 0 → (d t).2 = (d₀ t).2)
    (full : ∀ u c, ∃ γ : Γ, ∀ z, withPureCopies
      (markedInBasis p R base (mOneBasis p R q₀ hq₀ d₀)) γ z = heisenberg e (n : ZMod p) u c z)
    (u : I → ZMod p × ZMod p) (c : PairIndex I → ZMod p) :
    ∃ g : G, ∀ x, reduceRepresentation h (wordRepresentation k σ) g x =
      (Matrix.of fun i j : MarkWord I (PairIndex I) k =>
        ∏ t, markFieldMatrix (fun a : PairIndex I => a.val.1) (fun a => a.val.2)
          e (n : ZMod p) u c (i t) (j t)).mulVec x := by
  exact word_image k h σ e n hn (markedInBasis p R base (mOneBasis p R q hq d))
    (same_marked_image p R base q₀ q hq₀ hq d₀ d sameBase sameTorus e n full)
    restrict (column_reduction h σ n hn j P R hr fixed base restrict comm
      (mOneBasis p R q hq d) (columnEncode n P Q hQ b) act
      (columnEncode_coordinates h n j P R hr Q q hQ hq hc b d hd) pure) u c

end Q484.Height
