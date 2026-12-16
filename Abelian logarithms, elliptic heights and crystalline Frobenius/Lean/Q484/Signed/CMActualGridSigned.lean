import Q484.Signed.CMActualGrid
import Q484.Signed.CMSignedFamily

namespace Q484.Signed
open Q484.Height Q484.Crystal Q484.Mixed Q484.Rank
open scoped Classical

local instance cmGridSignedPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 6000000 in
theorem cm_actual_grid_signed {I : Type} [Fintype I] {ι : I → Type} [LinearOrder (Σ i, ι i)]
    [Finite (Σ i, ι i)] [Fintype (Col (Σ i, ι i) (PairIndex (Σ i, ι i)))]
    [DecidableEq (Col (Σ i, ι i) (PairIndex (Σ i, ι i)))]
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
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
        ∀ (t : (Σ i, ι i) → K) (mixed : PairIndex (Σ i, ι i) → K) (b : F),
          let Q := fun a : Σ i, ι i => ((R a.1).l : K) * (R a.1).q (v a.1 a.2)
          ∃ z : PairIndex (Σ i, ι i) → K,
          (∀ e, e.val.1.1 ≠ e.val.2.1 → z e = mixed e) ∧
          (∀ i a c,
            let e := (pairIndexEquiv (Σ i, ι i)).symm s(⟨i,a⟩,⟨i,c⟩)
            let S := fun w => bernardiSum (sigma_formal_chart_exists E' h1' h3').choose
              (((R i).l : K) * (R i).q (m • w))
            z e = bernardiUpperLog g ((d i (v i a + v i c) : K) * S (v i a) * S (v i c) /
              ((d i (v i a) : K) * (d i (v i c) : K) * S (v i a + v i c))) +
              t e.val.1 * ((m : K) * Q e.val.2) +
              (b : K) * ((m : K) * Q e.val.1) * ((m : K) * Q e.val.2)) ∧
          ∀ (H : ∀ i, Sym2 (ι i) → K) (U : Matrix (Fin 2) (Fin 2) ℂ),
          (∀ i a c, H i s(a,c) = heightPolar (R i).height (v i a) (v i c)) →
          HasMarkedGrids U (Sum.elim
            (fun a : (Σ i, ι i) × Fin 2 => if a.2 = 0 then (m : K) * Q a.1 else t a.1) z) →
          ∀ (J P Q₀ T : Matrix (Fin 2) (Fin 2) K) {α β : K}, α ≠ β →
            (J * !![α,0;0,β] = !![α,0;0,β] * J ∨
             J * !![α,0;0,β] = !![β,0;0,α] * J) →
            J.trace ∈ (⊥ : IntermediateField F K) →
            J.det ∈ (⊥ : IntermediateField F K) → J.det ≠ 0 →
            P ∈ cmMatrices (⊥ : IntermediateField F K).toSubfield →
            Q₀ ∈ cmMatrices (⊥ : IntermediateField F K).toSubfield →
            T = Q₀ * J * P →
            ∀ (l r A B u v₀ w z₀ : I → matrixField F T),
              (∀ i, l i ≠ 0) → (∀ i, r i ≠ 0) →
              (∀ i, u i ≠ 0) → (∀ i, w i ≠ 0) → (∀ i, B i ≠ 0) →
              (∀ i, u i * z₀ i - v₀ i * w i ≠ 0) →
              let y := fun j : I × Bool =>
                let i := j.1
                let c := if j.2 then signedSlope (A i) (B i) (w i) (z₀ i)
                  else signedSlope (A i) (B i) (u i) (v₀ i)
                ((l i : K) • ((Matrix.of fun a b => H i s(a,b)) +
                  (c : K) • Matrix.vecMulVec ((R i).q ∘ v i) ((R i).q ∘ v i))).det /
                    (r i : K) ^ 2
              (∃ exception : Option (I × Bool), AlgebraicIndependent (matrixField F T)
                (fun j : {j : I × Bool // some j ≠ exception} => y j.val)) ∧
              Set.Subsingleton {j | y j = 0} := by
  intro R
  obtain ⟨n,hn,all⟩ := cm_actual_grid W p K F E' D g hg ha' h1' h3' v hv
  refine ⟨n,hn,?_⟩
  intro m hm hd
  obtain ⟨d,good,fill⟩ := all m hm hd
  refine ⟨d,good,?_⟩
  intro t mixed b Q
  obtain ⟨z,cross,within,marks⟩ := fill t mixed b
  refine ⟨z,cross,within,?_⟩
  intro H U hH levels J P Q₀ T α β hab act htr hdet hne hp hq ht
    l r A B u v₀ w z₀ hl hr hu hw hB hpair y
  have hx := marks H U hH levels
  have hk := cm_frobenius_trdeg F J P Q₀ T hab act htr hdet hne hp hq ht
  obtain ⟨exception,hi⟩ := cm_signed_regulators (F := F) (K := matrixField F T) (L := K)
    (fun i => (R i).q ∘ v i) H hx hk l r
    (fun i => signedSlope (A i) (B i) (u i) (v₀ i))
    (fun i => signedSlope (A i) (B i) (w i) (z₀ i)) hl hr
    (fun i => signedSlope_ne _ _ _ _ _ _ (hu i) (hw i) (hB i) (hpair i))
  refine ⟨⟨exception,hi⟩, ?_⟩
  have hz (j : I × Bool) (hj : y j = 0) : some j = exception := by
    by_contra hn'
    have hh : Transcendental (matrixField F T) (y j) := hi.transcendental ⟨j,hn'⟩
    rw [hj] at hh
    exact hh isAlgebraic_zero
  intro i hi' j hj
  exact Option.some.inj ((hz i hi').trans (hz j hj).symm)

end Q484.Signed
