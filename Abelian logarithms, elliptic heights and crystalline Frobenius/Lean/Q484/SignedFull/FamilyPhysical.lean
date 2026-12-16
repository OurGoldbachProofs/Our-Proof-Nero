import Q484.SignedFull.Family
import Q484.Signed.CMPhysicalIndependent
import Q484.Signed.CMReceivingField
import Q484.Signed.CMResidual

namespace Q484.Signed
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Mixed Q484.Rank
open scoped Classical

local instance cmFullFamilyPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 6000000 in
theorem cm_family_physical {I : Type} [Fintype I] {ι : I → Type} [LinearOrder (Σ i, ι i)]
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
    (hP : LinearIndependent ℚ (fun a : Σ i, ι i => rationalTensor E'.toAffine.Point
      ((D a.1).isog.φ (bernardiShortPoint (W a.1) (D a.1).hW K (v a.1 a.2))))) :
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
          ∀ (H : ∀ i, Sym2 (ι i) → K) (U : Matrix (Fin 2) (Fin 2) ℂ),
            (∀ i a c, H i s(a,c) = heightPolar (R i).height (v i a) (v i c)) →
            ∀ (e N : ℂ) (V : (Σ i, ι i) → ℂ × ℂ) (Z : PairIndex (Σ i, ι i) → ℂ),
            N ≠ 0 → U.det ≠ 0 →
            let chart := (sigma_formal_chart_exists E' h1' h3').choose
            CMResiduals (fun j => j.val.1) (fun j => j.val.2) e N U V Z
              (projectMarks (cmReceivingFrame g (bernardiSum chart) Q (cmZeta E' chart ∘ Q)
              (fun a => ((S a : F) : K)) (fun a => (d a.1 (v a.1 a.2) : K))
              (fun j => ((A j : F) : K)) (E'.a₂ / 3))) →
            ∀ (J C B T : Matrix (Fin 2) (Fin 2) K) {α β : K}, α ≠ β →
              (J * !![α,0;0,β] = !![α,0;0,β] * J ∨
               J * !![α,0;0,β] = !![β,0;0,α] * J) →
              J.trace ∈ (⊥ : IntermediateField F K) →
              J.det ∈ (⊥ : IntermediateField F K) → J.det ≠ 0 →
              C ∈ cmMatrices (⊥ : IntermediateField F K).toSubfield →
              B ∈ cmMatrices (⊥ : IntermediateField F K).toSubfield →
              T = B * J * C →
              FamilyConclusions (F := F) T (fun i => (R i).q ∘ v i) H := by
  intro R
  obtain ⟨n,hn,all⟩ := cm_physical_independent W p K F E' D g hg ha' h1' h3' v hP
  refine ⟨n,hn,?_⟩
  intro m hm hd
  obtain ⟨d,good,rest⟩ := all m hm hd
  refine ⟨d,good,?_⟩
  intro P Q
  obtain ⟨S,A,y,hs,ha,hcross,hy,marks⟩ := rest
  refine ⟨S,A,y,hs,ha,hcross,hy,?_⟩
  intro H U hH e N V Z hN hU chart residual J C B T α β hab act htr hdet hne hc hb ht
  have levels := cm_grids_of_residuals _ _ e N U V Z _ hN hU residual
  have hx := marks H (cmZeta E' chart ∘ Q) U hH levels
  exact family_of_marks (fun i => (R i).q ∘ v i) H hx T
    (cm_frobenius_trdeg F J C B T hab act htr hdet hne hc hb ht)

end Q484.Signed
