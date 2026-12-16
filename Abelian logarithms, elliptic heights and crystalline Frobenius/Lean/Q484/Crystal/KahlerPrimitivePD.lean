import Q484.Crystal.KahlerPrimitive
import Q484.Crystal.PDExact

namespace Q484.Crystal
open KaehlerDifferential
universe u

variable {R : Type*} [CommRing R] {B T U S : Type u}
  [CommRing B] [CommRing T] [CommRing U] [CommRing S]
  [Algebra R B] [Algebra R T] [Algebra R U] [Algebra R S]
  [Algebra B T] [IsScalarTower R B T] [Algebra U S] [IsScalarTower R U S]
  {L J : Type*}

theorem pd_compare_equal {I : Ideal S} (h : DividedPowers I) (δ : S)
    (g k : ℕ →₀ S) (hd : pdDiff g = pdDiff k) (hc : g 0 = k 0) :
    pdEvaluate h δ g = pdEvaluate h δ k := by
  have hg := pdPrimitive_unique 0 (g-k) (by rw [map_sub,hd,sub_self])
    (by rw [Finsupp.sub_apply,hc,sub_self])
  rw [map_zero] at hg
  rw [sub_eq_zero.mp hg]

theorem kahler_add_ext {N : Type*} [AddCommGroup N] [Module R N]
    (f g : Ω[B⁄R] →ₗ[R] N) (h : ∀ x y : B, f (x • D R B y) = g (x • D R B y))
    (w : Ω[B⁄R]) : f w = g w := by
  have hw : w ∈ Submodule.span B (Set.range (D R B)) := by
    rw [span_range_derivation]
    trivial
  suffices ∀ c : B, f (c • w) = g (c • w) by simpa using this 1
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,rfl⟩ := hx
    exact fun c => h c y
  | zero => simp
  | add x y _ _ hx hy => intro c; rw [smul_add,map_add,map_add,hx,hy]
  | smul a x _ hx => intro c; rw [smul_smul,hx]

/-- Compare the two primitive expansions in one relative divided-power
coordinate, before evaluation in the overlap. -/
structure PrimitiveRestriction (P : PrimitiveSystem R B U L)
    (Q : PrimitiveSystem R T S J) (l : L → J) where
  ring_square : ∀ i x, Q.f (l i) (algebraMap B T x) = algebraMap U S (P.f i x)
  source_smul : ∀ i x y, P.pull i (x • D R B y) = P.f i x • P.pull i (D R B y)
  target_smul : ∀ i x y, Q.pull (l i) (x • D R T y) =
    Q.f (l i) x • Q.pull (l i) (D R T y)
  ideal : Ideal S
  powers : DividedPowers ideal
  step : L → L → S
  step_mem : ∀ i k, step i k ∈ ideal
  expansions : ∀ i k (x y : B), ∃ g t : ℕ →₀ S,
    pdEvaluate powers (step i k) g =
      Q.integral (l i) (l k) (KaehlerDifferential.map R R B T (x • D R B y)) ∧
    pdEvaluate powers (step i k) t = algebraMap U S (P.integral i k (x • D R B y)) ∧
    pdDiff g = pdDiff t ∧ g 0 = t 0

namespace PrimitiveRestriction
variable {P : PrimitiveSystem R B U L} {Q : PrimitiveSystem R T S J} {l : L → J}
  (H : PrimitiveRestriction P Q l)

include H in
theorem pull_square (i : L) (w : Ω[B⁄R]) :
    Q.pull (l i) (KaehlerDifferential.map R R B T w) =
      KaehlerDifferential.map R R U S (P.pull i w) := by
  refine kahler_add_ext ((Q.pull (l i)).comp
    ((KaehlerDifferential.map R R B T).restrictScalars R))
    (((KaehlerDifferential.map R R U S).restrictScalars R).comp (P.pull i)) ?_ w
  intro x y
  change Q.pull (l i) (KaehlerDifferential.map R R B T (x • D R B y)) =
    KaehlerDifferential.map R R U S (P.pull i (x • D R B y))
  rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul T x,
    H.target_smul, H.source_smul, map_smul, P.pull_D, Q.pull_D,
    KaehlerDifferential.map_D, H.ring_square, H.ring_square, algebraMap_smul]

include H in
theorem integral_square (i k : L) (w : Ω[B⁄R]) :
    Q.integral (l i) (l k) (KaehlerDifferential.map R R B T w) =
      algebraMap U S (P.integral i k w) := by
  refine kahler_add_ext ((Q.integral (l i) (l k)).comp
    ((KaehlerDifferential.map R R B T).restrictScalars R))
    ((IsScalarTower.toAlgHom R U S).toLinearMap.comp (P.integral i k)) ?_ w
  intro x y
  obtain ⟨g,t,hg,ht,hd,hc⟩ := H.expansions i k x y
  exact hg.symm.trans ((pd_compare_equal H.powers (H.step i k) g t hd hc).trans ht)

end PrimitiveRestriction

variable {C V : Type u} [CommRing C] [CommRing V] [Algebra R C] [Algebra R V]
  [Algebra C T] [IsScalarTower R C T] [Algebra V S] [IsScalarTower R V S]
  {M : Type*}

def PrimitiveCover.ofPD {P : PrimitiveSystem R B U L} {Q : PrimitiveSystem R C V M}
    {F : PrimitiveSystem R T S J} {l : L → J} {r : M → J}
    (left : PrimitiveRestriction P F l) (right : PrimitiveRestriction Q F r) :
    PrimitiveCover R B C T U V S L M J where
  left := P
  right := Q
  both := F
  l := l
  r := r
  lf := left.ring_square
  rf := right.ring_square
  lp := left.pull_square
  rp := right.pull_square
  li := left.integral_square
  ri := right.integral_square

end Q484.Crystal
