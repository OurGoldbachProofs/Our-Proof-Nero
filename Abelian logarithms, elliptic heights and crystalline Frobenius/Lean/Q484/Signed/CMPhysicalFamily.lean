import Q484.Signed.CMReceivingFrame
import Q484.Signed.CMActualFibre
import Q484.Signed.CMActualInternal
import Q484.Signed.CMLogRatio
import Q484.Signed.SigmaBernardiNonzero
import Q484.Signed.CMActualMarks
import Q484.Signed.CMPairFill
import Q484.Signed.CMCommonMarked
import Q484.Signed.CMFreeMarks
import Q484.Signed.SigmaBernardiData
import Q484.Height.PairGrid

namespace Q484.Signed
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Mixed Q484.Rank
open scoped Classical

local instance cmPhysicalPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 6000000 in
theorem cm_physical_family {I : Type} [Fintype I] {ι : I → Type} [LinearOrder (Σ i, ι i)]
    [Finite (Σ i, ι i)] [Fintype (Col (Σ i, ι i) (PairIndex (Σ i, ι i)))]
    [DecidableEq (Col (Σ i, ι i) (PairIndex (Σ i, ι i)))]
    (W : I → WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (E' : WeierstrassCurve K) [E'.IsElliptic]
    [∀ i q, TopologicalSpace (bernardiFibre (W i) q)]
    (D : ∀ i, SigmaBernardiData (W i) p K F E')
    (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p.val (RingHom.id K) g)
    (ha' : E'.a₂ ∈ F) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (v : ∀ i, ι i → ((W i).map (Int.castRingHom ℚ)).Point)
    (hv : ∀ i, LinearIndependent ℚ (fun j => rationalTensor _ (v i j))) :
    let R := fun i => (D i).result g hg ha' h1' h3'
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m → n ∣ m →
      ∃ d : ∀ i, ((W i).map (Int.castRingHom ℚ)).Point → F,
        (∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b →
          (R i).good (m • w) (d i w)) ∧
        let P := fun a : Σ i, ι i => (D a.1).isog.φ
          (bernardiShortPoint (W a.1) (D a.1).hW K (m • v a.1 a.2))
        let Q := fun a : Σ i, ι i => (m : K) * (((R a.1).l : K) * (R a.1).q (v a.1 a.2))
        (∀ a b, affineCoords E'.toAffine (P a) b ∈ F) →
        (∀ a, cmFibreS E' (P a) ≠ 0) →
        (∀ a b : Σ i, ι i, a.1 ≠ b.1 → ∀ c, affineCoords E'.toAffine (P a + P b) c ∈ F) →
        (∀ a b : Σ i, ι i, a.1 ≠ b.1 → cmFibreS E' (P a + P b) ≠ 0) →
        ∃ S : (Σ i, ι i) → Fˣ, ∃ A y : PairIndex (Σ i, ι i) → Fˣ,
          (∀ a, ((S a : F) : K) = cmFibreS E' (P a)) ∧
          (∀ i (a c : ι i), (A ((pairIndexEquiv (Σ i, ι i)).symm s(⟨i,a⟩,⟨i,c⟩)) : F) =
            d i (v i a + v i c)) ∧
          (∀ e, e.val.1.1 ≠ e.val.2.1 → ((A e : F) : K) = cmFibreS E' (P e.val.1 + P e.val.2)) ∧
          (∀ e, ((y e : F) : K) = cmFibreS E' (P e.val.2) * ((A e : F) : K) /
            ((d e.val.1.1 (v e.val.1.1 e.val.1.2) : K) * (d e.val.2.1 (v e.val.2.1 e.val.2.2) : K))) ∧
          ∀ (H : ∀ i, Sym2 (ι i) → K) (chi : (Σ i, ι i) → K) (U : Matrix (Fin 2) (Fin 2) ℂ),
            (∀ i a c, H i s(a,c) = heightPolar (R i).height (v i a) (v i c)) →
            HasMarkedGrids U (projectMarks (cmReceivingFrame g
              (bernardiSum (sigma_formal_chart_exists E' h1' h3').choose) Q chi
              (fun a => ((S a : F) : K)) (fun a => (d a.1 (v a.1 a.2) : K))
              (fun e => ((A e : F) : K)) (E'.a₂ / 3))) →
            AlgebraicIndependent F (fun a : Σ i, ι i ⊕ Sym2 (ι i) =>
              Sum.elim ((R a.1).q ∘ v a.1) (H a.1) a.2) := by
  intro R
  obtain ⟨n,hn,all⟩ := cm_actual_ratio W p K F E' D g hg ha' h1' h3' v hv
  refine ⟨n,hn,?_⟩
  intro m hm hd
  obtain ⟨d,good,pull⟩ := all m hm hd
  refine ⟨d,good,?_⟩
  intro P Q hxy hs hxySum hsSum
  obtain ⟨S,A,y,sval,inside,outside,yval⟩ := cm_actual_fibre E' F ha' P v d
    (cm_fibre_den_nonzero R v m d good) hxy hs hxySum hsSum
  refine ⟨S,A,y,sval,inside,outside,yval,?_⟩
  intro H chi U hH levels
  let b : F := ⟨E'.a₂ / 3,F.div_mem ha' (by simpa using F.natCast_mem 3)⟩
  let t := fun a => chi a - 1 / ((S a : F) : K)
  let T := bernardiSum (sigma_formal_chart_exists E' h1' h3').choose
  let z := cmCentralValue g T Q t (fun a => (d a.1 (v a.1 a.2) : K))
    (fun e => ((A e : F) : K)) (b : K)
  refine pull H t z b U hH ?_ levels
  exact cm_central_value_block g T m v (fun i => (R i).q) (fun i => ((R i).l : K)) t
    (fun i w => (d i w : K)) (fun e => ((A e : F) : K)) (b : K)
    (fun i a c => congrArg (fun x : F => (x : K)) (inside i a c))

end Q484.Signed
