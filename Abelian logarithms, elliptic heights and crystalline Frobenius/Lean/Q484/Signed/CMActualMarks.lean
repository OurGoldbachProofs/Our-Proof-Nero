import Q484.Signed.CMCommonMarked
import Q484.Signed.CMFreeMarks
import Q484.Signed.SigmaBernardiData
import Q484.Height.PairGrid

namespace Q484.Signed
open Q484.Height Q484.Crystal Q484.Mixed Q484.Rank
open scoped Classical

local instance cmActualPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 6000000 in
theorem cm_actual_marks {I : Type} [Fintype I] {ι : I → Type} [LinearOrder (Σ i, ι i)]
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
        ∀ (H : ∀ i, Sym2 (ι i) → K) (J : Sym2 (Σ i, ι i) → K)
          (t : (Σ i, ι i) → K) (z : PairIndex (Σ i, ι i) → K) (b : F)
          (U : Matrix (Fin 2) (Fin 2) ℂ),
          let Q := fun a : Σ i, ι i => ((R a.1).l : K) * (R a.1).q (v a.1 a.2)
          (∀ i a c, H i s(a,c) = heightPolar (R i).height (v i a) (v i c)) →
          (∀ i a c, J s(⟨i,a⟩,⟨i,c⟩) = heightPolar
            (fun w => (R i).val (m • w) (d i w) / (m : K)^2) (v i a) (v i c)) →
          (∀ e : PairIndex (Σ i, ι i), (m : K)^2 * J (pairIndexEquiv _ e) =
            z e - t e.val.1 * ((m : K) * Q e.val.2) -
            (b : K) * ((m : K) * Q e.val.1) * ((m : K) * Q e.val.2)) →
          HasMarkedGrids U (Sum.elim
            (fun a : (Σ i, ι i) × Fin 2 => if a.2 = 0 then (m : K) * Q a.1 else t a.1) z) →
          AlgebraicIndependent F (fun a : Σ i, ι i ⊕ Sym2 (ι i) =>
            Sum.elim ((R a.1).q ∘ v a.1) (H a.1) a.2) := by
  intro R
  obtain ⟨n,hn,all⟩ := cm_common_marked v (fun i => (R i).l) (fun i => (R i).μ)
    (fun i => (R i).r) (fun i => (R i).l_ne) (fun i => (R i).r_ne)
    (fun i => (R i).height) (fun i => (R i).q) (fun i => (R i).good)
    (fun i => (R i).val) (cm_free_marks_family v hv) (fun i => (R i).localData)
  refine ⟨n,hn,?_⟩
  intro m hm hd
  obtain ⟨d,good,pull⟩ := all m hm hd
  refine ⟨d,good,?_⟩
  intro H J t z b U Q hH hJ formula levels
  apply pull H Q J (fun _ _ => rfl) hH hJ
  refine joint_of_pair_grids Q t z J (m : F) b (Nat.cast_ne_zero.mpr hm.ne') ?_ U ?_
  · simp only [map_pow,map_natCast]
    exact formula
  · simpa only [map_natCast] using levels

end Q484.Signed
