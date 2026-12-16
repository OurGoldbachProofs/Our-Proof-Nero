import Q484.Curve.CyclicDensity
import Q484.Curve.TangentParameters

namespace Q484.Curve
open Q484.Geometry Filter Topology
open scoped Classical CategoryTheory.MonObj
variable {k E F ρ : Type} [Field k] [Fintype ρ]
  [NontriviallyNormedField E] [CharZero E] [Algebra k E]
  [NontriviallyNormedField F] [CharZero F] [Algebra k F]

/-- Local curve and differential data for one coordinate projection.
The variables here only involve regular parameters and field operations. -/
def projectionCurves (E : Type) [NontriviallyNormedField E] [CharZero E] [Algebra k E]
    (p : ℕ) (A B : AbelianVariety k) {d : ℕ}
    (C : A.parameters ρ) (D : B.parameters (Fin d))
    (f : B.points →+ A.points) (x : B.points) (R : Matrix ρ (Fin d) k) : Prop :=
  ∃ (T : (Fin d → E) →L[E] (ρ → E)) (H : (Fin d → E) → (ρ → E))
    (n : ℕ) (v : Fin d → E),
    (∀ w i, T w i = ∑ a, algebraMap k E (R i a) * w a) ∧
    HasFDerivAt H T 0 ∧ H 0 = 0 ∧ 0 < n ∧
    ∀ m : ℕ, 0 < m → ∃ u : E → (Fin d → E),
      u 0 = 0 ∧ HasDerivAt u ((m*n) • v) 0 ∧
      ∀ᶠ a : ℕ in atTop,
        u ((p : E)^a) = B.parameterValues D ((p^a) • ((m*n) • x)) ∧
        H (u ((p : E)^a)) = A.parameterValues C (f ((p^a) • ((m*n) • x)))

theorem projectionCurves_log (p : ℕ) (hp : 0 < p) (hc : ‖(p : E)‖ < 1)
    (A B : AbelianVariety k) {d : ℕ}
    (C : A.parameters ρ) (D : B.parameters (Fin d))
    (L : A.points →+ (ρ → E)) (l : B.points →+ (Fin d → E))
    (hL : A.normalizedLog p C L) (hl : B.normalizedLog p D l)
    (f : B.points →+ A.points) (x : B.points) (R : Matrix ρ (Fin d) k)
    (hr : projectionCurves E p A B C D f x R) (i : ρ) :
    L (f x) i = ∑ a, algebraMap k E (R i a) * l x a := by
  obtain ⟨T,H,n,v,hT,hH,hz,hn,h⟩ := hr
  rw [tangent_log_image p hp hc A B C D L l hL hl f x T H hH hz n hn v h, hT]

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
  [CompleteSpace E] [IsAlgClosed E] [CompleteSpace F] [IsAlgClosed F]

theorem common_of_regular_charts
    (main : allPlacesAbelianLogarithm)
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime] [NormedAlgebra ℚ_[p] E] [NormedAlgebra ℚ_[q] F]
    (hp : ‖(p : E)‖ < 1) (hq : ‖(q : F)‖ < 1)
    (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (hd' : Dense {z : F | IsAlgebraic ℚ_[q] z})
    (A : AbelianVariety k) (Γ : AddSubgroup A.points) (C : A.parameters ρ)
    (L : A.points →+ (ρ → E)) (N : A.points →+ (ρ → F))
    (hL : A.normalizedLog p C L) (hN : A.normalizedLog q C N)
    (components : ∀ S : Set A.points, S.Finite →
      ∃ (B : AbelianVariety k) (d : ℕ) (D : B.parameters (Fin d))
        (m : ℕ) (H : AddSubgroup (S → A.points)) (e : B.points ≃+ H)
        (R : S → Matrix ρ (Fin d) k) (top : TopologicalSpace (S → A.points)),
        letI := top
        let x := fun j : S => j.val
        B.goodParameters D ∧ 0 < m ∧
        (letI : TopologicalSpace B.points := schemePointZariski B.variety
         Continuous (fun z : H => e.symm z)) ∧
        (H : Set (S → A.points)) ⊆ closure (AddSubgroup.zmultiples x : Set (S → A.points)) ∧
        m • x ∈ H ∧ Continuous (fun y : S → A.points => m • y) ∧
        Function.Surjective (fun y : H => m • y) ∧
        ∀ (b : B.points) (j : S) (f : B.points →+ A.points), (∀ y, f y = (e y).val j) →
          projectionCurves E p A B C D f b (R j) ∧ projectionCurves F q A B C D f b (R j)) :
    logPreimage Γ L E = logPreimage Γ N F ∧
    ∀ v : ρ → k, algebraMap k E ∘ v ∈ Submodule.span E (L '' (Γ : Set A.points)) ↔
      algebraMap k F ∘ v ∈ Submodule.span F (N '' (Γ : Set A.points)) := by
  apply common_of_cyclic_closures main p q hd hd' A Γ L N
  intro S hs
  obtain ⟨B,d,D,m,H,e,R,top,hD,hm,compat,inside,mem,hc,surj,charts⟩ := components S hs
  letI := top
  obtain ⟨b,f,dense,hf,he⟩ := cyclic_tuple_witness B (fun j : S => j.val) m H e
    compat inside mem hc surj
  refine ⟨B,d,D,b,m,f,R,hD,dense,hm,hf,?_,?_⟩
  · intro l hl j
    exact projectionCurves_log p (Fact.out : Nat.Prime p).pos hp A B C D L l hL hl
      (f j) b (R j) (charts b j (f j) (he j)).1
  · intro l hl j
    exact projectionCurves_log q (Fact.out : Nat.Prime q).pos hq A B C D N l hN hl
      (f j) b (R j) (charts b j (f j) (he j)).2

end Q484.Curve

