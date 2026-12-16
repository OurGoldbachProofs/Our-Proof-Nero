import Q484.Mixed.MarkedEquation
import Q484.Mixed.AbelianDisk
import Q484.Mixed.TorusRows
import Q484.Main.LocalDivisions

open CategoryTheory Filter Topology NormedSpace
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry
attribute [local instance] VectorExtension.ambientTopology

set_option maxHeartbeats 1200000 in
theorem marked_rows {K L T : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [Fintype T]
    {A : AbelianVariety K} (E : VectorExtension A) (milne : A.MilneFiniteFlat)
    (R : E.points) (dense : DenseRange (fun m : ℤ =>
      pointSupport A.variety (m • E.project (fieldSource K) R).toMul))
    {p : ℕ} [hp : Fact p.Prime] [CompleteSpace L]
    [NormedAlgebra ℚ_[p] L] [IsScalarTower ℚ ℚ_[p] L]
    {d : ℕ} (C : E.parameters (Fin d)) (good : E.goodParameters C)
    (l : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C l)
    (expA : (Fin d → L) → E.ambientPoints L)
    (he : ContinuousAt expA 0) (h0 : expA 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin d → L) × (Fin d → L)), expA (z.1 + z.2) = expA z.1 + expA z.2)
    (hder : HasFDerivAt (E.ambientCoord C ∘ expA) (ContinuousLinearMap.id L (Fin d → L)) 0)
    (han : AnalyticAt L (E.ambientCoord C ∘ expA) 0)
    (u : Kˣ) (hu : (u : K) = p) (a : T → Kˣ)
    (hind : independentModP u a) (logp : Kˣ →* Multiplicative L)
    (hl : NormalizedLog p (algebraMap K L) logp)
    (f : MvPolynomial (Fin d ⊕ T) ℚ) (hf : f ≠ 0)
    (hz : MvPolynomial.aeval (Sum.elim (l R) (fun i => (logp (a i)).toAdd)) f = 0)
    (W : Set (Fin d → L)) (hw : W ∈ 𝓝 0) (V : Set L) (hv : V ∈ 𝓝 0) :
    ∃ e k : ℕ, 0 < e ∧ 0 < k ∧ ∃ v : T → ℤ,
    ∃ M : E.points × Additive (T → Kˣ),
      M.1 = (e * k) • R ∧
      DenseRange (fun n : ℤ => pointSupport A.variety
        (n • E.project (fieldSource K) M.1).toMul) ∧
      (∀ i, u ^ v i ∈ Subgroup.zpowers u) ∧
      (∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈ (⊥ : Subgroup Kˣ) ⊔ Subgroup.zpowers u → m = 0) ∧
      M.2.toMul = (fun i => (a i ^ e / u ^ v i) ^ k) ∧
      (∀ t : L, ‖t‖ ≤ 1 → t • l M.1 ∈ W) ∧
      (∀ i, (logp (M.2.toMul i)).toAdd ∈ V) ∧
      (∀ N : ℕ, ¬ p ∣ N → ∃ z : vectorPoints E T L,
        N • z = vectorMarked E T M ∧ ∀ j : ℕ,
        (j • z).1 = expA (((j : L) / (N : L)) • l M.1) ∧
        ∀ i, ((j • z).2.toMul i : L) =
          exp (((j : L) / (N : L)) * (logp (M.2.toMul i)).toAdd)) ∧
      ∃ r : MvPolynomial (Fin d ⊕ T) ℚ, r ≠ 0 ∧
        MvPolynomial.aeval (Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)) r = 0 := by
  let : IsUltrametricDist L := (local_norm p L).1
  obtain ⟨m,hm,hmm⟩ := abelianDisk E p C good l hn R expA he h0 ha hder han _
    (Q484.Main.local_divisions (L := L) p expA h0 ha W hw)
  obtain ⟨e,k,he',hk,hdv,v,M,hM,hD,hu',hi,hmu,hnear,hr⟩ :=
    marked_equation E milne R dense (algebraMap K L) u hu a hind logp hl l f hf hz m hm
      _ (Filter.inter_mem hv (Metric.eball_mem_nhds (0 : L) (padic_exp_radius_pos p L)))
  have h := hmm (e*k) (dvd_mul_of_dvd_right hdv e)
  rw [← hM] at h
  refine ⟨e,k,he',hk,v,M,hM,hD,hu',hi,hmu,h.1.1,fun i => (hnear i).1.1,?_,hr⟩
  intro N hN
  have hn0 : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr (fun e => hN (by rw [e]; exact dvd_zero p))
  obtain ⟨x,hx⟩ := torus_rows hp.out (local_norm p L).2.2.1
    (fun i => (logp (M.2.toMul i)).toAdd)
    (fun i => by simpa only [Metric.mem_eball, edist_zero_right] using (hnear i).1.2) N hN
  obtain ⟨hd,ha'⟩ := h.1.2 N hN
  refine ⟨(expA ((N : L)⁻¹ • l M.1), x), Prod.ext (hd.trans h.2) ?_,
    fun j => ⟨(ha' j).symm,hx j⟩⟩
  change N • x = (vectorMarked E T (L := L) M).2
  apply Additive.toMul.injective
  funext i
  apply Units.ext
  change ((N • x).toMul i : L) = algebraMap K L (M.2.toMul i : K)
  rw [hx, div_self hn0, one_mul, (hnear i).2.1]

end Q484.Mixed


