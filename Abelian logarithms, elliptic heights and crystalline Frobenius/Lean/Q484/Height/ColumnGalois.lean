import Q484.Height.ColumnGeometric
import Q484.Height.GeometricPoincare
import Q484.Height.MarkedTower
import Q484.Height.EllipticLift

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction

variable {I K M L : Type} [LinearOrder I] [Fintype I]
  [Field K] [Field M] [Field L] [Algebra K L] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L] [Normal K M] [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  (W : WeierstrassCurve.Affine K)
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
  (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
  (ha : ∀ m : ℕ, m ≠ 0 → Nat.card (killedBy m (Point (W.baseChange L))) = m ^ 2)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => algebraicBettiBasis W L exp Λ hexp hinj exactness
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))
local notation "FinPts" => schemePoints G (Over.mk (fieldSpecMap K M))

theorem galois_column_image (N : ℕ) [NeZero N] (k : ℕ)
    (n : ℤ) (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (Q : FinPts) (hQ : N • Q = restrictPoints G (fieldPointArrow K M) R)
    (onto : Function.Surjective (torsionProjection N (towerPoints K M L G)))
    (onto₀ : Function.Surjective (torsionProjection N (towerPoints K M L B)))
    (i : (PairIndex I → Additive Lˣ) →+ ExtPts) (π : ExtPts →+ (I → El))
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : ∀ y, π y = 0 ↔ ∃ z, i z = y)
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : El => m • a))
    (b₀ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ El)
    (hb₀ : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) y, b₀ (g • y) = g • b₀ y) :
    let P := restrictPoints G (fieldPointArrow K M) R
    let r := restrictPoints G (fieldPointArrow K L) R
    ∃ (β : killedBy N (schemePoints B (Over.mk (fieldSpecMap K M))) ≃+ ZMod N × ZMod N)
      (b : killedBy N FinPts ≃+ TorsionCoords I N),
    ∀ (p : ℕ) [Fact p.Prime] (h : p ∣ N) (hn : (n : ZMod p) ≠ 0)
      (base : ∀ g : weierstrassKernel W L p, g • (n • r) = n • r)
      (e : ZMod p) (q₀ : ExtPts) (hq₀ : p • q₀ = n • r)
      (d : killedBy p ExtPts ≃+ TorsionCoords I p)
      (hd : ∀ z, (d z).1 = coordinateKilledBy p I (BaseCoord p (NeZero.ne p) (ha _ (NeZero.ne p)))
        (torsionProjection p π z))
      (ht : ∀ w, d (torsionProjection p i w) = (0,coordinateKilledBy p (PairIndex I)
        (bettiRoot p (canonicalRoot L p (NeZero.ne p)) (canonicalRoot_primitive L p (NeZero.ne p))) w))
      (full : ∀ u c, ∃ gaux : weierstrassKernel W L p, ∀ z, withPureCopies
        (markedInBasis p (n • r) base (mOneBasis p (n • r) q₀ hq₀ d)) gaux z = heisenberg e (n : ZMod p) u c z)
      (u : I → ZMod p × ZMod p) (c : PairIndex I → ZMod p),
    ∃ g : M ≃ₐ[K] M, ∀ x, reduceRepresentation h (wordRepresentation k
      (columnProduct (columnLinear N P Q hQ (fun g : M ≃ₐ[K] M => smul_extendPoints g R) b)
        (pureRepresentation N β))) g x =
      (Matrix.of fun a a' : MarkWord I (PairIndex I) k =>
        ∏ t, markFieldMatrix (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
          e (n : ZMod p) u c (a t) (a' t)).mulVec x := by
  intro P r
  let j₀ := b₀.toAddMonoidHom.comp (towerPoints K M L B)
  have hj₀ : Function.Injective j₀ := b₀.injective.comp (towerPoints_injective K M L B)
  have onto' : Function.Surjective (torsionProjection N j₀) := by
    intro z
    obtain ⟨w,hw⟩ := onto₀ ⟨b₀.symm z.val,by
      change N • b₀.symm z.val = 0
      rw [← map_nsmul,show N • z.val = 0 from z.property,map_zero]⟩
    refine ⟨w,Subtype.ext ?_⟩
    change b₀ (towerPoints K M L B w.val) = z.val
    exact (congrArg b₀ (congrArg Subtype.val hw)).trans (b₀.apply_symm_apply _)
  let β := (AddEquiv.ofBijective (torsionProjection N j₀)
    ⟨fun _ _ eq => Subtype.ext (hj₀ (congrArg Subtype.val eq)),onto'⟩).trans
    (BaseCoord N (NeZero.ne N) (ha _ (NeZero.ne N)))
  have hr : towerPoints K M L G P = r := by
    have h : towerArrow K M L ≫ fieldPointArrow K M = fieldPointArrow K L := by
      apply Over.OverMorphism.ext
      exact Over.w (towerArrow K M L)
    change Additive.ofMul (towerArrow K M L ≫ fieldPointArrow K M ≫ R.toMul) =
      Additive.ofMul (fieldPointArrow K L ≫ R.toMul)
    rw [← Category.assoc,h]
  obtain ⟨b,hb⟩ := geometric_column_image W exp Λ hexp hinj exactness ha N k β n
    (towerPoints K M L G) P (n • r) (by rw [map_zsmul,hr])
    (fun g : M ≃ₐ[K] M => smul_extendPoints g R) Q hQ (towerPoints_injective K M L G)
    onto i π hi hπ hex (splitTorus_divisible N (NeZero.pos N)) j₀ hj₀
  refine ⟨β,b,?_⟩
  intro p inst h hn base e q₀ hq₀ d hd ht full u c
  have hm := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) h) (NeZero.pos p)
  have da : Function.Surjective (fun a : ExtPts => (N/p) • a) := by
    intro y
    choose x hx using fun t => div (N/p) hm (π y t)
    obtain ⟨z,hz,_⟩ := lift_division_point (N/p) i π hπ hex
      (splitTorus_divisible (N/p) hm) y x (funext hx)
    exact ⟨z,hz⟩
  exact hb p h hn (weierstrassKernel W L p) base (fun g => g.val.restrictNormal M)
    (fun g => towerPoints_commutes K M L G g.val)
    (fun g y => (congrArg b₀ (towerPoints_commutes K M L B g.val y)).trans
      (hb₀ ⟨p,inst.out⟩ g _))
    (fun g z hz => weierstrassKernel_torsion W L p ⟨z,hz⟩ g) da e q₀ hq₀ d hd ht full u c

end Q484.Height
