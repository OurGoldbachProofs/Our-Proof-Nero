import Q484.Geometry.CyclicMultiple
import Q484.Height.WeierstrassAdele
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height WeierstrassCurve.Affine

variable {L : Type} [Field L] [IsAlgClosed L]

theorem curve_closed_multiple (A : AbelianVariety L) (x : A.points)
    (hx : A.cyclicDense x) (H : AddSubgroup A.points)
    (closed : letI := schemePointZariski A.variety
              IsClosed (H : Set A.points))
    (multiple : ∃ m : ℕ, 0 < m ∧ m • x ∈ H) : H = ⊤ := by
  letI := schemePointZariski A.variety
  obtain ⟨m,hm,h⟩ := multiple
  have hd : Dense (AddSubgroup.zmultiples (m • x) : Set A.points) :=
    A.cyclicDense_nsmul hx hm
  have hs : (AddSubgroup.zmultiples (m • x) : Set A.points) ⊆ H :=
    (AddSubgroup.zmultiples_le.mpr h : AddSubgroup.zmultiples (m • x) ≤ H)
  apply top_unique
  intro y _
  exact closure_minimal hs closed (hd y)

variable {I K : Type} [Field K] [Algebra K L] [DecidableEq K] [DecidableEq L]
  (W : WeierstrassCurve.Affine K)
local notation "El" => Point (W.baseChange L)

/-- Relative openness in the Tate module of a closed subgroup containing
a positive multiple suffices, independently of the choice of division tower. -/
theorem curve_bertrand_open (P : I → W.Point) (tower : Nat.Primes → ℕ → I → El)
    (start : ∀ l j, l.val • tower l 0 j = weierstrassBasePoint W L (P j))
    (step : ∀ m k i, m.val • tower m (k+1) i = tower m k i)
    (A : AbelianVariety L) (b : A.points ≃+ (I → El))
    (dense : A.cyclicDense (b.symm (fun i => weierstrassBasePoint W L (P i))))
    (H : AddSubgroup A.points)
    (closed : letI := schemePointZariski A.variety
              IsClosed (H : Set A.points))
    (multiple : ∃ m : ℕ, 0 < m ∧ m • b.symm (fun i => weierstrassBasePoint W L (P i)) ∈ H)
    (relative : letI : TopologicalSpace El := ⊥
                ∃ V : Set (adelicTate I El), IsOpen V ∧
                  ((adelicKummerMap W L P tower start step).range : Set (adelicTate I El)) =
                    V ∩ {x | ∀ l n, b.symm (x.val l n) ∈ H}) :
    letI : TopologicalSpace El := ⊥
    IsOpen ((adelicKummerMap W L P tower start step).range : Set (adelicTate I El)) := by
  letI : TopologicalSpace El := ⊥
  obtain ⟨V,hV,he⟩ := relative
  have hh := curve_closed_multiple A _ dense H closed multiple
  rw [he, hh]
  simpa using hV

end Q484.JointCrystal
