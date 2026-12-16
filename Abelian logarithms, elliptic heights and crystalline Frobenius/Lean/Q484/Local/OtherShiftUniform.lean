import Q484.Local.OtherShiftCost
import Q484.Local.OtherTuple
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange MvPolynomial
open NumberField Module Finset
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

variable {I T K : Type} [Field K] [NumberField K] [Fintype I] [Fintype T] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space I K) (i : I)
    {D : Over (Spec (.of K))} (j : D ⟶ A.variety)

theorem otherShiftUniform [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (hggk : GGKComparison (K := K) A)
    (cert : ∀ k l : T → I, ShiftCertificate (A := A) e i j k l) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      (N : ℕ), 0 < N → ∀ (t : T → A.pointsOver F), (∀ r, N • t r = 0) →
      (Pi.lift (fun r => (t r).toMul)).left (⊥ : PrimeSpectrum F) ∉
        closure (Set.range (incidenceMap T j).left) →
      ∃ height : FinitePlace F → ℝ, (∀ v, 0 ≤ height v) ∧
        (∀ q : Finset (FinitePlace F), (∑ v ∈ q, height v / finrank ℚ F) ≤ G) ∧
        ∀ (v : FinitePlace F) (x : A.pointsOver F) (k : T → I)
          (hy : ∀ r, (t r + x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (k r)),
          let y := fun p : T × I => pivotRatios e (k p.1) (t p.1 + x) (hy p.1) p.2
          (∀ p, v (y p) ≤ 1) →
          ∃ coeff : T → F, (1 : F) = ∑ r, coeff r * y (r,i) ∧
            ∀ r, v (coeff r) ≤ Real.exp (height v) := by
  obtain ⟨H,hH,tuple⟩ := otherTuple e he hggk T
  choose G hG fixed using fun k l => otherShiftCost (A := A) e i j k l (cert k l) H hH
  refine ⟨∑ k, ∑ l, G k l,sum_nonneg fun k _ => sum_nonneg fun l _ => hG k l,?_⟩
  intro F _ _ _ N hN t ht avoid
  obtain ⟨l,hl,hz⟩ := tuple F N hN t ht
  choose height hn hc solve using fun k => fixed k l F t hl avoid hz
  refine ⟨fun v => ∑ k, height k v,fun v => sum_nonneg fun k _ => hn k v,?_,?_⟩
  · intro q
    simp only [sum_div]
    rw [sum_comm]
    exact sum_le_sum fun k _ => (hc k q).trans (single_le_sum (fun l _ => hG k l) (mem_univ l))
  intro v x k hy y hunit
  obtain ⟨a,ha,hb⟩ := solve k v x hy hunit
  exact ⟨a,ha,fun r => (hb r).trans (Real.exp_le_exp.mpr
    (single_le_sum (fun k _ => hn k v) (mem_univ k)))⟩

end Q484.Local

