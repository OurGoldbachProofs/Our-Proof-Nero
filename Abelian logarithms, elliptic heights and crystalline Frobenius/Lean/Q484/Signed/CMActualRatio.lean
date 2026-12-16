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
open Q484.Height Q484.Crystal Q484.Mixed Q484.Rank
open scoped Classical

local instance cmRatioPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 6000000 in
theorem cm_actual_ratio {I : Type} [Fintype I] {ι : I → Type} [LinearOrder (Σ i, ι i)]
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
        ∀ (H : ∀ i, Sym2 (ι i) → K)
          (t : (Σ i, ι i) → K) (z : PairIndex (Σ i, ι i) → K) (b : F)
          (U : Matrix (Fin 2) (Fin 2) ℂ),
          let Q := fun a : Σ i, ι i => ((R a.1).l : K) * (R a.1).q (v a.1 a.2)
          (∀ i a c, H i s(a,c) = heightPolar (R i).height (v i a) (v i c)) →
          (∀ i a c,
            let e := (pairIndexEquiv (Σ i, ι i)).symm s(⟨i,a⟩,⟨i,c⟩)
            let S := fun w => bernardiSum (sigma_formal_chart_exists E' h1' h3').choose
              (((R i).l : K) * (R i).q (m • w))
            bernardiUpperLog g ((d i (v i a + v i c) : K) * S (v i a) * S (v i c) /
              ((d i (v i a) : K) * (d i (v i c) : K) * S (v i a + v i c))) =
            z e - t e.val.1 * ((m : K) * Q e.val.2) -
            (b : K) * ((m : K) * Q e.val.1) * ((m : K) * Q e.val.2)) →
          HasMarkedGrids U (Sum.elim
            (fun a : (Σ i, ι i) × Fin 2 => if a.2 = 0 then (m : K) * Q a.1 else t a.1) z) →
          AlgebraicIndependent F (fun a : Σ i, ι i ⊕ Sym2 (ι i) =>
            Sum.elim ((R a.1).q ∘ v a.1) (H a.1) a.2) := by
  intro R
  obtain ⟨n,hn,all⟩ := cm_actual_internal W p K F E' D g hg ha' h1' h3' v hv
  choose k hk nz using fun i => (R i).uniform_nonzero
  refine ⟨n * ∏ i, k i, Nat.mul_pos hn (Finset.prod_pos (fun i _ => hk i)),?_⟩
  intro m hm hd
  obtain ⟨d,good,pull⟩ := all m hm ((dvd_mul_right _ _).trans hd)
  refine ⟨d,good,?_⟩
  intro H t z b U Q hH ratio levels
  refine pull H t z b U hH ?_ levels
  intro i a c
  have hi : k i ∣ m := (Finset.dvd_prod_of_mem k (Finset.mem_univ i)).trans
    ((dvd_mul_left _ _).trans hd)
  have ha := nz i m hi (v i a) _ (good i a c _ (.inl rfl))
  have hc := nz i m hi (v i c) _ (good i a c _ (.inr (.inl rfl)))
  have hp := nz i m hi (v i a + v i c) _ (good i a c _ (.inr (.inr rfl)))
  exact (cm_log_ratio g (fun w => (d i w : K))
    (fun w => bernardiSum (sigma_formal_chart_exists E' h1' h3').choose
      (((R i).l : K) * (R i).q (m • w))) (v i a) (v i c) m hm
    ha.1 hc.1 hp.1 ha.2 hc.2 hp.2).trans (ratio i a c)

end Q484.Signed
