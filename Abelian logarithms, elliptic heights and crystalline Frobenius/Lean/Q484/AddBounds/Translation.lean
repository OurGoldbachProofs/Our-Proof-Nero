import Q484.AddBounds.ThreeCharts
import Q484.Geometry.AffineEval
import Q484.AddBounds.Origin
import Q484.AddBounds.Renorm
import Q484.Main.UniformTranslation

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Q484.Main

open scoped CategoryTheory.MonObj
namespace Q484.AddBounds
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
attribute [local instance] sectionAlgebra

variable {I K : Type} [Field K] [Fintype I] {A : AbelianVariety K}
    (L : Type) [NontriviallyNormedField L] [Algebra K L] [IsUltrametricDist L]
    (f : A.variety.left ⟶ space I K)

def originCoord (b : I) (h : (A.origin.left ≫ f) (⊥ : PrimeSpectrum K) ∈ U K b)
    (k : I) : K :=
  sectionValue (U K b) (sectionEquiv K b (ratio K b k)) (A.origin.left ≫ f) h

theorem translation_from_charts
    (graphs : ∀ b : I, ∀ h : (A.origin.left ≫ f) (⊥ : PrimeSpectrum K) ∈ U K b,
      ∃ (T : I × I → Over (Spec (.of K))) (X : ∀ t, Fin 3 × I → Γ((T t).left, ⊤)),
      (∀ t, Function.Surjective (MvPolynomial.aeval (R := K) (X t))) ∧
      (∀ t i j, X t (0,i) * X t (2,j) - X t (0,j) * X t (2,i) ∈
        Ideal.span (Set.range (fun k => X t (1,k) - algebraMap K Γ((T t).left, ⊤) (originCoord f b h k)))) ∧
      ∀ (P Y : A.pointsOver L) (x y z : I → L),
        Normalized (P.toMul.left ≫ f) x → Normalized (Y.toMul.left ≫ f) y →
        Normalized ((P+Y).toMul.left ≫ f) z → y b = 1 →
        ∀ a c : I, x a = 1 → z c = 1 →
        ∃ e : Γ((T (a,c)).left, ⊤) →ₐ[K] L, (∀ i, e (X (a,c) (0,i)) = x i) ∧
          (∀ i, e (X (a,c) (1,i)) = y i) ∧ ∀ i, e (X (a,c) (2,i)) = z i) :
    translationCross L f := by
  intro o ho
  obtain ⟨b,hb⟩ := ho.unit
  obtain ⟨h,he⟩ := origin_coordinates f o ho b hb
  obtain ⟨T,X,gen,mem,lift⟩ := graphs b h


  obtain ⟨C,hC,bound⟩ := three_charts X gen (fun _ => originCoord f b h) mem
    (fun a => ‖algebraMap K L a‖) (fun _ => norm_nonneg _)
  refine ⟨C,hC,?_⟩
  intro P Y x y z hx hy hz δ hd hdif i j
  by_cases hsmall : δ < 1
  · obtain ⟨w,hw,hw₁,hwδ⟩ := renorm_close hy ho hsmall hdif hb
    obtain ⟨a,ha⟩ := hx.unit
    obtain ⟨c,hc⟩ := hz.unit
    obtain ⟨e,ex,ew,ez⟩ := lift P Y x w z hx hw hz hw₁ a c ha hc
    have hs (t : Fin 3 × I) : ‖e (X (a,c) t)‖ ≤ 1 := by
      obtain ⟨r,k⟩ := t
      fin_cases r
      · exact (congrArg norm (ex k)).le.trans (hx.bound k)
      · exact (congrArg norm (ew k)).le.trans (hw.bound k)
      · exact (congrArg norm (ez k)).le.trans (hz.bound k)
    have hdiff (k : I) : ‖e (X (a,c) (1,k)) - algebraMap K L (originCoord f b h k)‖ ≤ δ := by
      rw [ew]
      simpa only [originCoord, he k] using hwδ k
    simpa only [ex,ez] using bound L (fun _ => rfl) (a,c) e hs δ hd.le hdiff i j
  · exact (cross_le_large hx hz (le_of_not_gt hsmall) i j).trans
      (le_mul_of_one_le_left hd.le hC)

end
end Q484.AddBounds


