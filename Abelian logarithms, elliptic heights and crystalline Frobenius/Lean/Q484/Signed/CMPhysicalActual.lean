import Q484.Signed.CMPhysicalFamily
import Q484.Signed.CMUniformFibre
import Q484.Signed.CMFibreActualImage
import Q484.Signed.BernardiShortHom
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

local instance cmPhysicalActualPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 6000000 in
theorem cm_physical_actual {I : Type} [Fintype I] {ι : I → Type} [LinearOrder (Σ i, ι i)]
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
    (free : ∀ a b : Σ i, ι i, ∀ m : ℕ, 0 < m →
      m • ((D a.1).isog.φ (bernardiShortPoint (W a.1) (D a.1).hW K (v a.1 a.2)) +
        (D b.1).isog.φ (bernardiShortPoint (W b.1) (D b.1).hW K (v b.1 b.2))) ≠ 0)
    (sep : ∀ a b : Σ i, ι i, a.1 ≠ b.1 → ∀ m : ℕ, 0 < m →
      m • (D b.1).isog.φ (bernardiShortPoint (W b.1) (D b.1).hW K (v b.1 b.2)) ≠
      m • (D a.1).isog.φ (bernardiShortPoint (W a.1) (D a.1).hW K (v a.1 a.2)))
    (hv : ∀ i, LinearIndependent ℚ (fun j => rationalTensor _ (v i j))) :
    let R := fun i => (D i).result g hg ha' h1' h3'
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m → n ∣ m →
      ∃ d : ∀ i, ((W i).map (Int.castRingHom ℚ)).Point → F,
        (∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b →
          (R i).good (m • w) (d i w)) ∧
        let P := fun a : Σ i, ι i => (D a.1).isog.φ
          (bernardiShortPoint (W a.1) (D a.1).hW K (m • v a.1 a.2))
        let Q := fun a : Σ i, ι i => (m : K) * (((R a.1).l : K) * (R a.1).q (v a.1 a.2))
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
  obtain ⟨n,hn,all⟩ := cm_physical_family W p K F E' D g hg ha' h1' h3' v hv
  let P₀ := fun a : Σ i, ι i => (D a.1).isog.φ
    (bernardiShortPoint (W a.1) (D a.1).hW K (v a.1 a.2))
  let q := fun a : Σ i, ι i => ((R a.1).l : K) * (R a.1).q (v a.1 a.2)
  let chart := Classical.choice (sigma_formal_chart_exists E' h1' h3').choose_spec
  have eq (m : ℕ) (a : Σ i, ι i) : (D a.1).isog.φ
      (bernardiShortPoint (W a.1) (D a.1).hW K (m • v a.1 a.2)) = m • P₀ a := by
    rw [bernardi_short_nsmul,map_nsmul]
  have pts : ∀ m : ℕ, 0 < m → n ∣ m → ∀ a, chart.atPoint ((m : K)*q a) (m • P₀ a) := by
    intro m hm hd a
    obtain ⟨d,good,_⟩ := all m hm hd
    have h := (good a.1 a.2 a.2 _ (.inl rfl)).1
    rw [← eq]
    have he : (m : K)*q a = ((R a.1).l : K) * (R a.1).q (m • v a.1 a.2) := by
      dsimp only [q]
      rw [map_nsmul,nsmul_eq_mul,mul_left_comm]
    rw [he]
    exact h
  obtain ⟨N,hN,dN,val⟩ := cm_uniform_fibre p.val h1' h3' chart P₀ q n hn pts free
  refine ⟨N,hN,?_⟩
  intro m hm hd
  obtain ⟨d,good,pull⟩ := all m hm (dN.trans hd)
  refine ⟨d,good,?_⟩
  intro P Q
  have point (a : Σ i, ι i) : P a = m • P₀ a := eq m a
  have mem (a : Σ i, ι i) := (D a.1).image_mem ha' h1' h3' (m • v a.1 a.2)
  obtain ⟨single,both⟩ := val m hm hd
  refine pull mem ?_ ?_ ?_
  · intro a
    change cmFibreS E' (P a) ≠ 0
    rw [point]
    exact single a
  · intro a b hab
    refine cm_fibre_cross_mem E' F ha' h1' h3' (P a) (P b) (mem a) (mem b) ?_ ?_
    · rw [point,point]
      exact sep a b hab m hm
    · rw [point,point]
      intro h
      apply free a b m hm
      rw [smul_add]
      exact add_eq_zero_iff_eq_neg.mpr (by rw [h,neg_neg])
  · intro a b _
    change cmFibreS E' (P a + P b) ≠ 0
    rw [point,point]
    exact (both a b).2

end Q484.Signed

