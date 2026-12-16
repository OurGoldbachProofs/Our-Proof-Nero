import Q484.HeightFull.LabelSplit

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

theorem galois_label_image (N : ℕ) [NeZero N]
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

    let σ := columnProduct (columnLinear N P Q hQ (fun g : M ≃ₐ[K] M => smul_extendPoints g R) b)
      (pureRepresentation N β)
    ∃ g : M ≃ₐ[K] M, ∀ m Y,
      columnSplit I p (reduceRepresentation h σ g ((columnSplit I p).symm (m,Y))) =
        (mOneAct e 1 u c m,Y) := by
  intro P r
  obtain ⟨β,b,act⟩ := galois_column_image W exp Λ hexp hinj exactness ha G B N 1 n R Q hQ
    onto onto₀ i π hi hπ hex div b₀ hb₀
  refine ⟨β,b,?_⟩
  intro p inst h hn base e q₀ hq₀ d hd ht full u c σ
  obtain ⟨g,hg⟩ := act p h hn base e q₀ hq₀ d hd ht full u (fun a => (n : ZMod p) * c a)
  refine ⟨g,?_⟩
  intro m Y
  have hc : (fun a => (n : ZMod p) * c a / (n : ZMod p)) = c := by
    funext a
    field_simp
  rw [label_word_one h σ g (markFieldMatrix (fun a : PairIndex I => a.val.1)
    (fun a => a.val.2) e (n : ZMod p) u (fun a => (n : ZMod p) * c a)) hg,
    markFieldMatrix_mulVec,label_split,hc,LinearEquiv.apply_symm_apply]

end Q484.Height
