import Q484.Mixed.AnalyticMark
import Q484.Main.Recovery
import Q484.Geometry.LocalNorm
import Q484.Mixed.LogSmall
import Q484.Mixed.Mark
import Q484.Mixed.DenseMultiple
import Q484.Mixed.VectorPoints
import Q484.Mixed.NormalizeCompletion

open Q484.Geometry CategoryTheory NormedSpace Topology
open scoped CategoryTheory.MonObj

namespace Q484.Mixed

theorem marked_equation {K F I T : Type} [Field K] [NumberField K]
    [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F] [Fintype T]
    {A : AbelianVariety K} (E : VectorExtension A) (milne : A.MilneFiniteFlat)
    (R : E.points) (dense : DenseRange (fun m : ℤ =>
      pointSupport A.variety (m • E.project (fieldSource K) R).toMul))
    {p : ℕ} [hp : Fact p.Prime] [CompleteSpace F]
    [NormedAlgebra ℚ_[p] F] [IsScalarTower ℚ ℚ_[p] F]

    (embed : K →+* F)
    (u : Kˣ) (hu : (u : K) = p) (a : T → Kˣ)
    (hind : independentModP u a) (logp : Kˣ →* Multiplicative F) (hl : NormalizedLog p embed logp)
    (l : E.points →+ (I → F)) (f : MvPolynomial (I ⊕ T) ℚ) (hf : f ≠ 0)
    (hz : MvPolynomial.aeval (Sum.elim (l R) (fun i => (logp (a i)).toAdd)) f = 0)
    (d : ℕ) (hd : 0 < d) (V : Set F) (hv : V ∈ 𝓝 (0 : F)) :

    ∃ e k : ℕ, 0 < e ∧ 0 < k ∧ d ∣ k ∧ ∃ v : T → ℤ,
    ∃ M : E.points × Additive (T → Kˣ),
      M.1 = (e * k) • R ∧
      DenseRange (fun n : ℤ => pointSupport A.variety
        (n • E.project (fieldSource K) M.1).toMul) ∧
      (∀ i, u ^ v i ∈ Subgroup.zpowers u) ∧
      (∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈ (⊥ : Subgroup Kˣ) ⊔ Subgroup.zpowers u → m = 0) ∧
      M.2.toMul = (fun i => (a i ^ e / u ^ v i) ^ k) ∧
      (∀ i, (logp (M.2.toMul i)).toAdd ∈ V ∧
        exp (logp (M.2.toMul i)).toAdd = embed (M.2.toMul i : K) ∧
        logp (M.2.toMul i) = (logp (a i)) ^ (e * k)) ∧
      ∃ r : MvPolynomial (I ⊕ T) ℚ, r ≠ 0 ∧
        MvPolynomial.aeval (Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)) r = 0 := by
  have hsmall := (Q484.Geometry.local_norm p F).2.2.1
  obtain ⟨g,hg,e,k,he,hk,hdv,v,M,hM,hD,hu',hi,hm,hnear⟩ :=
    analytic_mark E milne R dense hsmall embed u hu a hind d hd V hv
  have heq := (normalized_log_exists_unique hsmall embed).unique hg hl
  subst g
  refine ⟨e,k,he,hk,hdv,v,M,hM,hD,hu',hi,hm,hnear,?_⟩
  by_contra bad
  have hind' : AlgebraicIndependent ℚ
      (Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)) :=
    algebraicIndependent_iff.mpr (fun r hr => Classical.byContradiction fun hne =>
      bad ⟨r,hne,hr⟩)
  apply hf
  refine algebraicIndependent_iff.mp (Q484.Main.unscale
    (Sum.elim (l R) (fun i => (logp (a i)).toAdd)) ((e * k : ℕ) : ℚ)
    (by exact_mod_cast (Nat.mul_pos he hk).ne') ?_) f hz
  have he' : (fun i => (((e * k : ℕ) : ℚ) : F) *
      Sum.elim (l R) (fun j => (logp (a j)).toAdd) i) =
      Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd) := by
    funext i
    rcases i with i | i
    · simp [hM, nsmul_eq_mul]
    · rw [Sum.elim_inr, Sum.elim_inr, (hnear i).2.2, Rat.cast_natCast]
      exact (nsmul_eq_mul (e * k) (logp (a i)).toAdd).symm
  rwa [he']

end Q484.Mixed
