import Q484.AddChange.Division
import Q484.AddChange.Cost
import Q484.AddChange.Pivot
import Q484.AddChange.LogFinite
import Q484.AddChange.Restriction
import Q484.AddChange.BaseConstants

open NumberField Filter Q484.Main
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
variable {K I D : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (i : I) (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) ≤ V)

variable [Fintype I] [NumberField K] [Finite D] (f : D → Γ(E.total.left,V))

private theorem natInv {F : Type} [Field F] [NumberField F] (v : FinitePlace F)
    (n : ℕ) (hn : 0 < n) : 1 ≤ (v (n:F))⁻¹ := by
  have hp : 0 < v (n:F) := lt_of_le_of_ne (NonnegHomClass.apply_nonneg v _)
    (Ne.symm ((map_ne_zero v).mpr (Nat.cast_ne_zero.mpr hn.ne')))
  rw [one_le_inv₀ hp]
  exact (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one
    (by simp) (map_one v)

include he hV in
theorem rowLocal (R : E.points) :
    ∃ (M : ℕ) (d C : ℝ), 0 < M ∧ 0 ≤ d ∧ 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      (Y : E.ambientPoints F) (n j : ℕ), 0 < n → j ≤ n →
      n • Y = j • restrictPoints E.total (fieldPointArrow K F) R →
      ∀ (hy : (E.project _ Y).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i)
        (hb : Y.toMul.left (⊥ : PrimeSpectrum F) ∈ V),
      let x := pivotRatios e i (E.project _ Y) hy
      (∀ (v : FinitePlace F) k, v (ambientEval V Y.toMul hb (f k)) ≤
        Real.exp (Real.log ((v (M:F))⁻¹) + d * (logSize x v.1 +
          (Real.log ((v (M:F))⁻¹) + Real.log ((v (n:F))⁻¹))))) ∧
      (∀ (v : InfinitePlace F) k, ‖v.embedding (ambientEval V Y.toMul hb (f k))‖ ≤
        Real.exp (C + d * logSize x v.1)) := by
  obtain ⟨d,C,H,B,G,hC,hH,hB,hG,hg,ha,hf⟩ := division_bounds E e he i V hV f R
  obtain ⟨M,hM,hm⟩ := base_constants (fun v => max (B v) (G v))
    (fun v => (hB v).trans (le_max_left _ _)) (by
      filter_upwards [hg] with v hv
      rw [hv.1,hv.2,max_self])
  refine ⟨M,d,Real.log C + d * Real.log H,hM,Nat.cast_nonneg _,
    add_nonneg (Real.log_nonneg hC) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hH)),?_⟩
  intro F _ _ _ Y n j hn hj hY hy hb x
  constructor
  · intro v k
    obtain ⟨w,t,ht,L,inst,ult,alg,σ,hσ,hw⟩ := finiteExtension K v
    let a := chosenChart e (E.project _ (changePoint E σ Y))
    have hp := pivot e i _ hy σ a (size x v.1) (one_le_size x v.1)
      (fun l => (hσ _).le.trans (le_size x v.1 l))
    obtain ⟨hb',hval⟩ := hf w t ht L hw _ a n j hn (change_relation E σ Y R n j hY)
      _ (one_le_size x v.1) hp
    rw [← hσ, change_eval σ V Y.toMul hb hb']
    refine (hval k).trans ?_
    have hs : ((w (M:K))⁻¹)^t = (v (M:F))⁻¹ := by
      rw [Real.inv_rpow (NonnegHomClass.apply_nonneg w _), ← hw, map_natCast,
        ← map_natCast σ M, hσ]
    have hn' : ‖(n:L)‖ = v (n:F) := by rw [← map_natCast σ n, hσ]
    rw [hn',div_eq_mul_inv]
    have hb0 := zero_le_one.trans (hB w)
    exact logFinite d ((Real.rpow_le_rpow hb0 ((le_max_left _ _).trans (hm w)) ht.le).trans hs.le)
      ((Real.rpow_le_rpow (zero_le_one.trans (hG w))
        ((le_max_right _ _).trans (hm w)) ht.le).trans hs.le)
      (one_le_size x v.1) (natInv v M hM) (natInv v n hn) (Real.rpow_nonneg hb0 _)
  · intro v k
    letI : Algebra K ℂ := (v.embedding.comp (algebraMap K F)).toAlgebra
    let σ : F →ₐ[K] ℂ := { v.embedding with commutes' := fun _ => rfl }
    let a := chosenChart e (E.project _ (changePoint E σ Y))
    have hp := pivot e i _ hy σ a (size x v.1) (one_le_size x v.1)
      (fun l => (InfinitePlace.norm_embedding_eq v _).le.trans (le_size x v.1 l))
    obtain ⟨hb',hval⟩ := ha _ a n j hn (change_relation E σ Y R n j hY) hj
      _ (one_le_size x v.1) hp
    change ‖σ (ambientEval V Y.toMul hb (f k))‖ ≤ _
    rw [change_eval σ V Y.toMul hb hb']
    exact (hval k).trans (logComplex C H _ d hC hH (one_le_size x v.1))

end Q484.AddChange

