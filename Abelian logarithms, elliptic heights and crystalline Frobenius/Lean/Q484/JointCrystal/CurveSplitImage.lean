import Q484.JointCrystal.CurveConcrete
import Q484.Height.ColumnDescend
import Q484.Height.ColumnFixed
import Q484.Height.ColumnGrading
namespace Q484.JointCrystal
open Q484.Height
open Q484.Readout Q484.Crystal Q484.Stopping Q484.Upper

variable {E A G Γ I : Type} [AddCommGroup E] [AddCommGroup A]
  [Group G] [Group Γ] [DistribMulAction G E] [DistribMulAction Γ A]
  [LinearOrder I] [Fintype I] {p N : ℕ}

variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  [Fact p.Prime] [NeZero N]

theorem curve_split_column_image {Y Z Y₀ Z₀ : Type} [AddCommGroup Y₀] [DistribMulAction G Y₀] [AddCommGroup Z₀] [DistribMulAction Γ Z₀] [AddCommGroup Y] [DistribMulAction G Y]
    [AddCommGroup Z] [DistribMulAction Γ Z]
    (k : ℕ) (h : p ∣ N) (β₀ : killedBy N Y₀ ≃+ ZMod N × ZMod N) (β : killedBy N Y ≃+ ZMod N × ZMod N)
    (n : ℤ) (hn : (n : ZMod p) ≠ 0) (j : E →+ A) (P : E) (R : A) (hr : j (n • P) = R)
    (fixed : ∀ g : G, g • P = P) (fixedN : ∀ g : G, g • (n • P) = n • P) (base : ∀ g : Γ, g • R = R)
    (restrict : Γ → G) (comm : ∀ γ y, j (restrict γ • y) = γ • j y)
    (e : ZMod p) (Q : E) (hQ : N • Q = P)
    (b : killedBy N E ≃+ TorsionCoords I N)
    (hj : Function.Injective j)
    (onto : Function.Surjective (torsionProjection N j))
    (div : Function.Surjective (fun a : A => (N/p) • a))
    (j₂ : Y₀ →+ Z₀) (hj₂ : Function.Injective j₂)
    (comm₂ : ∀ γ y, j₂ (restrict γ • y) = γ • j₂ y)
    (fix₂ : ∀ (γ : Γ) (z : Z₀), p • z = 0 → γ • z = z)
    (j₀ : Y →+ Z) (hj₀ : Function.Injective j₀)
    (comm₀ : ∀ γ y, j₀ (restrict γ • y) = γ • j₀ y)
    (fix : ∀ (γ : Γ) (z : Z), p • z = 0 → γ • z = z)
    (q₀ : A) (hq₀ : p • q₀ = R) (d₀ : killedBy p A ≃+ TorsionCoords I p)
    (ab : ∀ z, (d₀ (columnTorsion h j z)).1 =
      fun i => (ZMod.castHom h (ZMod p) ((b z).1 i).1, ZMod.castHom h (ZMod p) ((b z).1 i).2))
    (tor : ∀ z, (b z).1 = 0 → (d₀ (columnTorsion h j z)).2 =
      fun a => ZMod.castHom h (ZMod p) ((b z).2 a))
    (full : ∀ u c, ∃ γ : Γ, ∀ z, withPureCopies
      (markedInBasis p R base (mOneBasis p R q₀ hq₀ d₀)) γ z = heisenberg e (n : ZMod p) u c z)
    (u : I → ZMod p × ZMod p) (c : PairIndex I → ZMod p) :
    ∃ g : G, ∀ x, reduceRepresentation h (wordRepresentation k (columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β))) g x =
      (Matrix.of fun i j : MarkWord I (PairIndex I) k =>
        ∏ t, markFieldMatrix (fun a : PairIndex I => a.val.1) (fun a => a.val.2)
          e (n : ZMod p) u c (i t) (j t)).mulVec x := by
  have surj := columnTorsion_surjective h j onto div
  obtain ⟨d,hd⟩ := column_descend h j hj b surj
  obtain ⟨hb,ht⟩ := column_grading h j b d d₀ surj hd ab tor
  have hq : p • ((N/p) • j (n • Q)) = R := by
    rw [← mul_smul,Nat.mul_div_cancel' h,← map_nsmul,smul_comm N n,hQ,hr]
  exact curve_concrete_column_image k h β₀ β n hn j P R hr fixed fixedN base restrict comm e
    Q _ hQ hq rfl b d hd (column_fixed h j₂ hj₂ restrict comm₂ fix₂) (column_fixed h j₀ hj₀ restrict comm₀ fix)
    q₀ hq₀ d₀ hb ht full u c

end Q484.JointCrystal
