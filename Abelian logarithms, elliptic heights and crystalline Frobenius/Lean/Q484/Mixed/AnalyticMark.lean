import Q484.Mixed.LogSmall
import Q484.Mixed.Mark
import Q484.Mixed.DenseMultiple
import Q484.Mixed.VectorPoints
import Q484.Mixed.NormalizeCompletion

open Q484.Geometry CategoryTheory NormedSpace Topology
open scoped CategoryTheory.MonObj

namespace Q484.Mixed

theorem analytic_mark {K F T : Type} [Field K] [NumberField K]
    [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F] [Fintype T]
    {A : AbelianVariety K} (E : VectorExtension A) (milne : A.MilneFiniteFlat)
    (R : E.points) (dense : DenseRange (fun m : ℤ =>
      pointSupport A.variety (m • E.project (fieldSource K) R).toMul))
    {p : ℕ} [hp : Fact p.Prime] [CompleteSpace F]
    [NormedAlgebra ℚ_[p] F] [IsScalarTower ℚ ℚ_[p] F]
    (hsmall : ‖(p : F)‖ < 1)
    (embed : K →+* F)
    (u : Kˣ) (hu : (u : K) = p) (a : T → Kˣ)
    (hind : independentModP u a)
    (d : ℕ) (hd : 0 < d) (V : Set F) (hv : V ∈ 𝓝 (0 : F)) :
    ∃ logp : Kˣ →* Multiplicative F, NormalizedLog p embed logp ∧
    ∃ e k : ℕ, 0 < e ∧ 0 < k ∧ d ∣ k ∧ ∃ v : T → ℤ,
    ∃ M : E.points × Additive (T → Kˣ),
      M.1 = (e * k) • R ∧
      DenseRange (fun n : ℤ => pointSupport A.variety
        (n • E.project (fieldSource K) M.1).toMul) ∧
      (∀ i, u ^ v i ∈ Subgroup.zpowers u) ∧
      (∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈ (⊥ : Subgroup Kˣ) ⊔ Subgroup.zpowers u → m = 0) ∧
      M.2.toMul = (fun i => (a i ^ e / u ^ v i) ^ k) ∧
      ∀ i, (logp (M.2.toMul i)).toAdd ∈ V ∧
        exp (logp (M.2.toMul i)).toAdd = embed (M.2.toMul i : K) ∧
        logp (M.2.toMul i) = (logp (a i)) ^ (e * k) := by
  obtain ⟨logp,hlog,_⟩ := normalized_log_exists_unique hsmall embed
  obtain ⟨ε,hε,hs⟩ := hlog.small hv
  obtain ⟨e,k,he,hk,hdv,v,M,hM,hD,hu',hi,hm,hnear⟩ :=
    choose_mark E milne R dense ℚ_[p] hp.out hsmall embed logp u hu
      (hlog.kill u hu) a hind d hd ε hε
  refine ⟨logp,hlog,e,k,he,hk,hdv,v,M,hM,hD,hu',hi,hm,?_⟩
  intro i
  obtain ⟨h1,h2⟩ := hs _ (hnear i).1
  exact ⟨h1,h2,(hnear i).2⟩

end Q484.Mixed
